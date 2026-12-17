import ComplexFiberBundle.Geometry.HodgeVariation.JointLinearMeasurements
import ComplexFiberBundle.Geometry.HodgeVariation.AdjointSemiharmonic

noncomputable section
open Set Filter LieAlgebra MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation

open OrbitDefect OrbitDefect.CompactJet OrbitDefect.FramedJet
open LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {Γ : Type*} [Group Γ]

/-- A linear action bounded on the measurement unit ball extends
to continuous linear equivalences on the closure of the measured data. -/
theorem measured_action {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [AddCommGroup V] [Module ℂ V] (t : V →ₗ[ℂ] E)
    (f : Γ → Module.End ℂ V) (h₁ : ∀ x, f 1 x = x)
    (hm : ∀ g h x, f (g*h) x = f g (f h x))
    (hb : ∀ g, ∀ x : ℕ → V, (∀ n, ‖t (x n)‖ ≤ 1) → ∃ C : ℝ, ∀ n, ‖t (f g (x n))‖ ≤ C) :
    ∃ R : Γ →* (Measured t ≃L[ℂ] Measured t),
      ∀ g x, R g (measureIn t x) = measureIn t (f g x) := by
  choose L hL using fun g => lift_to_measured t t (f g) (hb g)
  have one (y : Measured t) : L 1 y = y := by
    refine isClosed_property (p := fun z => L 1 z = z) (dense_measureIn t)
      (isClosed_eq (L 1).continuous continuous_id) ?_ y
    intro x
    rw [hL,h₁]
  have mul (g h : Γ) (y : Measured t) : L (g*h) y = L g (L h y) := by
    refine isClosed_property (p := fun z => L (g*h) z = L g (L h z)) (dense_measureIn t)
      (isClosed_eq (L (g*h)).continuous ((L g).continuous.comp (L h).continuous)) ?_ y
    intro x
    rw [hL,hL,hL,hm]
  let R : Γ →* (Measured t ≃L[ℂ] Measured t) := {
    toFun g := {
      toLinearMap := (L g).toLinearMap
      invFun := L g⁻¹
      left_inv := fun y => (mul g⁻¹ g y).symm.trans (by rw [inv_mul_cancel,one])
      right_inv := fun y => (mul g g⁻¹ y).symm.trans (by rw [mul_inv_cancel,one])
      continuous_toFun := (L g).continuous
      continuous_invFun := (L g⁻¹).continuous }
    map_one' := ContinuousLinearEquiv.ext (funext one)
    map_mul' := fun g h => ContinuousLinearEquiv.ext (funext (mul g h)) }
  exact ⟨R,hL⟩

variable {S ι L : Type*} [TopologicalSpace S]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {P : HiggsData J}
    {F : Γ → ι → ℂ → Module.End ℂ L}

namespace GaugeIso.AdjointFamily

variable (H : AdjointFamily P F)

def formMap (g : Γ) (r : ℂ → ℂ) : Module.End ℂ (forms J r) where
  toFun := (H.symmetry g).actForm
  map_add' v w := by
    apply Subtype.ext
    funext i z
    exact map_add (F g i z) _ _
  map_smul' c v := by
    apply Subtype.ext
    funext i z
    exact map_smul (F g i z) c _

theorem formMap_one (r : ℂ → ℂ) (v : forms J r) : H.formMap 1 r v = v := by
  apply Subtype.ext
  funext i z
  change F 1 i z (v.val i z) = _
  by_cases hz : z ∈ (j.e i).target
  · exact H.one i z hz _
  · rw [v.property.1 i z hz,map_zero]

theorem formMap_mul (r : ℂ → ℂ) (a b : Γ) (v : forms J r) :
    H.formMap (a*b) r v = H.formMap a r (H.formMap b r v) := by
  apply Subtype.ext
  funext i z
  change F (a*b) i z (v.val i z) = F a i z (F b i z (v.val i z))
  by_cases hz : z ∈ (j.e i).target
  · exact H.mul a b i z hz _
  · rw [v.property.1 i z hz,map_zero,map_zero,map_zero]

def fullMap (g : Γ) : Module.End ℂ (baseForms j × Bar J × Hol J) :=
  LinearMap.prodMap LinearMap.id
    (LinearMap.prodMap (H.formMap g star) (H.formMap g id))

theorem fullMap_one (x : baseForms j × Bar J × Hol J) : H.fullMap 1 x = x :=
  Prod.ext rfl (Prod.ext (H.formMap_one _ _) (H.formMap_one _ _))

theorem fullMap_mul (g h : Γ) (x : baseForms j × Bar J × Hol J) :
    H.fullMap (g*h) x = H.fullMap g (H.fullMap h x) :=
  Prod.ext rfl (Prod.ext (H.formMap_mul _ _ _ _) (H.formMap_mul _ _ _ _))

include H in
/-- Multiplication by the holomorphic local endomorphism preserves
every finite order of the componentwise derivative bounds. -/
theorem scalarJets_map (g : Γ) (i : ι) {k : ℕ} {u : ℕ → ℂ → L}
    (hu : ScalarJets (j.e i).target k u) :
    ScalarJets (j.e i).target k (fun n z => F g i z (u n z)) := by
  intro l
  let e := Module.finBasis ℂ L
  have hs (r) (z : ℂ) (hz : z ∈ (j.e i).target) :
      ContDiffAt ℝ ∞ (fun w => l (F g i w (e r))) z := by
    have h : AnalyticAt ℂ (fun w => l (F g i w (e r))) z :=
      DifferentiableOn.analyticAt (s := (j.e i).target)
        (fun w hw => ((H.symmetry g).hol i w hw (e r) l).differentiableWithinAt)
        ((j.e i).open_target.mem_nhds hz)
    exact (h.contDiffAt (n := ∞)).restrict_scalars ℝ
  have ho := (j.e i).open_target
  apply (JetBound.sum ho (v := fun r n z => l (F g i z (e r)) * e.coord r (u n z))
    (fun r => (hu (e.coord r)).mul ho (a := fun z => l (F g i z (e r))) (hs r))).congr ho
  intro n z _
  change _ = l (F g i z (u n z))
  conv_rhs => rw [← e.sum_repr (u n z)]
  simp only [map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable {α : Type*} [Fintype α] {W : α → Set ℂ} {μ : ∀ a, Measure (W a)} {k : ℕ}
    (i : α → ι) (hm : ∀ a, DiskArea (μ a)) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hc : ∀ x : S, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))

include hm hw hc in
theorem measuredMixed (t : MixedForm J →ₗ[ℂ] MixedArray L μ k)
    (ht : ∀ v, MixedRows i (t v) v) :
    ∃ R : Γ →* (Measured t ≃L[ℂ] Measured t), ∀ g v,
      R g (measureIn t v) = measureIn t ((H.symmetry g).actForm v) := by
  let r := fun z : ℂ => star z * z
  apply measured_action t (fun g => H.formMap g r) (H.formMap_one r) (H.formMap_mul r)
  intro g v hv
  have h := GaugeSource.mixed_bound i hm hw hc t (ContinuousLinearMap.id ℂ _) ht v hv
  exact Coordinates.mixed_array_bound i hm hw (fun n => H.formMap g r (v n))
    (fun n => t (H.formMap g r (v n))) (fun _ => ht _) (fun q => H.scalarJets_map g q (h q))

open OrbitDefect.TensorJet

section

variable {Q Z G ν η : Type*} [TopologicalSpace Q]
    [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {D : PrincipalJet J} {A : Atlas Q (ℂ × Z) S G ν} {B : Charts G Z η} {e : η}

include H in
private theorem difference_jets (g : Γ) (q : ι) {r : ℂ → ℂ} (v : ℕ → forms J r)
    (hv : ScalarJets (j.e q).target k (fun n => (v n).val q)) :
    ScalarJets (j.e q).target k (fun n => ((H.symmetry g).actForm (v n) - v n).val q) := by
  have ho := (j.e q).open_target
  apply ((H.scalarJets_map g q hv).add (hv.neg ho) ho).congr ho
  intro n z _
  exact (sub_eq_add_neg _ _).symm

/-- The base component is unchanged. The difference with the original
measurement is thus measured at zero Beltrami coefficient. -/
theorem measuredFull (C : Coordinates A B e D) (M : HitchinConnection P D)
    (i : α → ι) (hm : ∀ a, DiskArea (μ a)) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hc : ∀ x : S, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))
    (T : (baseForms j × Bar J × Hol J) →ₗ[ℂ] FullArray Z μ k)
    (hT : ∀ m b p, FullRows i (T (baseForm m,b,p)) (C.rawRead M m b p)) :
    ∃ R : Γ →* (Measured T ≃L[ℂ] Measured T), ∀ g m b p,
      R g (measureIn T (baseForm m,b,p)) =
        measureIn T (baseForm m,(H.symmetry g).actForm b,(H.symmetry g).actForm p) := by
  suffices h : ∃ R : Γ →* (Measured T ≃L[ℂ] Measured T), ∀ g x,
      R g (measureIn T x) = measureIn T (H.fullMap g x) by
    obtain ⟨R,hR⟩ := h
    exact ⟨R,fun g m b p => hR g (baseForm m,b,p)⟩
  apply measured_action T H.fullMap H.fullMap_one H.fullMap_mul
  intro g x hx
  let m := fun n => baseRead (x n).1
  let b := fun n => (x n).2.1
  let p := fun n => (x n).2.2
  obtain ⟨_,hb,hp⟩ := C.recover_raw_jets M i hm hw hc m b p (T ∘ x)
    (fun n => hT (m n) (b n) (p n)) hx
  let u : ℕ → Bar J × Hol J := fun n =>
    ((H.symmetry g).actForm (b n) - b n,(H.symmetry g).actForm (p n) - p n)
  have hu (q : ι) : ScalarJets (j.e q).target k (fun n => (u n).1.val q) ∧
      ScalarJets (j.e q).target k (fun n => (u n).2.val q) :=
    ⟨H.difference_jets g q b (hb q),H.difference_jets g q p (hp q)⟩
  obtain ⟨R,hR⟩ := C.raw_bound M i hm hw (baseRead 0)
    (fun n => T (0,u n)) u (fun n => hT (baseRead 0) (u n).1 (u n).2) hu
  refine ⟨1+R,fun n => ?_⟩
  have eq : H.fullMap g (x n) = x n + (0,u n) := by
    apply Prod.ext
    · exact (add_zero _).symm
    · apply Prod.ext
      · change (H.symmetry g).actForm (b n) = b n + ((H.symmetry g).actForm (b n) - b n)
        abel
      · change (H.symmetry g).actForm (p n) = p n + ((H.symmetry g).actForm (p n) - p n)
        abel
  rw [eq,map_add]
  exact (norm_add_le _ _).trans (add_le_add (hx n) (hR n))

end

end GaugeIso.AdjointFamily
end ComplexFiberBundle.Geometry.HodgeVariation
end
