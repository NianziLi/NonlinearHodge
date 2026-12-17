import ComplexFiberBundle.Geometry.HodgeVariation.AdjointRigidity
noncomputable section

open Complex LieAlgebra Set Filter
open scoped ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
  [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}
  {A : ι → ℂ → Module.End ℂ L}

namespace MetricStabilizer

private theorem expand (T : Module.End ℂ L) (x : L) (l : L →ₗ[ℂ] ℂ) :
    l (T x) = ∑ k, (Module.finBasis ℂ L).coord k x * l (T ((Module.finBasis ℂ L) k)) := by
  let e := Module.finBasis ℂ L
  calc
    _ = l (T (∑ k, e.coord k x • e k)) := congrArg (fun y => l (T y)) (e.sum_repr x).symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,e]

variable (hA : MetricStabilizer P A)

include hA in
theorem on_dbar (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    {f : ℂ → L} {d : L} (hf : DbarAt f z d) :
    DbarAt (fun w => A i w (f w)) z (A i z d) := by
  intro l
  let e := Module.finBasis ℂ L
  rw [show (fun w => l (A i w (f w))) =
      (fun w => ∑ k, e.coord k (f w) * l (A i w (e k))) from funext fun _ => expand _ _ _,
      expand (A i z) d]
  refine ScalarBar.sum (z := z) Finset.univ
    (fun k w => e.coord k (f w) * l (A i w (e k)))
    (fun k => e.coord k d * l (A i z (e k))) ?_
  intro k
  simpa only [mul_zero,zero_add] using
    (hf (e.coord k)).mul (ScalarBar.ofHol (hA.hol i z hz (e k) l))

omit [FiniteDimensional ℂ L] in
private theorem bar_germ {f g : ℂ → L} {a : L} {z : ℂ}
    (hf : DbarAt f z a) (he : f =ᶠ[𝓝 z] g) : DbarAt g z a := by
  intro l
  obtain ⟨D,hD,hd⟩ := hf l
  refine ⟨D,hD.congr_of_eventuallyEq ?_,hd⟩
  filter_upwards [he] with w hw using congrArg l hw.symm

include hA in
theorem on_chern (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    {f : ℂ → L} {d : L} (hf : ChernAt P i f z d) :
    ChernAt P i (fun w => A i w (f w)) z (A i z d) := by
  unfold ChernAt at hf ⊢
  rw [← hA.dagger i z hz]
  apply bar_germ (hA.on_dbar i z hz hf)
  filter_upwards [(j.e i).open_target.mem_nhds hz] with w hw using hA.dagger i w hw (f w)

include hA in
theorem on_fixed_chern (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (m : ℂ → ℂ) {d : L} (hf : ChernAt P i (fun w => m w • higgsPart P i w) z d) :
    ChernAt P i (fun w => m w • higgsPart P i w) z (A i z d) := by
  apply bar_germ (hA.on_chern i z hz hf)
  filter_upwards [(j.e i).open_target.mem_nhds hz] with w hw
  simp only [map_smul,hA.fixed i w hw]

def actForm {r : ℂ → ℂ} (hA : MetricStabilizer P A) (u : forms J r) : forms J r :=
  ⟨fun i z => A i z (u.val i z),by
    refine ⟨?_,?_,?_⟩
    · intro i z hz
      simp only [u.property.1 i z hz,map_zero]
    · intro i z hz l
      let e := Module.finBasis ℂ L
      rw [show (fun w => l (A i w (u.val i w))) =
          (fun w => ∑ k, e.coord k (u.val i w) * l (A i w (e k))) from
            funext fun _ => expand _ _ _]
      refine ContDiffAt.sum fun k _ => (u.property.2.1 i z hz (e.coord k)).mul ?_
      have h : AnalyticAt ℂ (fun w => l (A i w (e k))) z :=
        DifferentiableOn.analyticAt (s := (j.e i).target)
          (fun w hw => (hA.hol i w hw (e k) l).differentiableWithinAt)
          ((j.e i).open_target.mem_nhds hz)
      exact (h.contDiffAt (n := ∞)).restrict_scalars ℝ
    · intro i k x hi hk
      simp only [u.property.2.2 i k x hi hk,map_smul,hA.glue i k x hi hk]⟩

include hA in
theorem fixed_adj (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    A i z (adjointPart P i z) = adjointPart P i z := by
  rw [adjointPart,hA.dagger i z hz,hA.fixed i z hz]

theorem on_semi {m : BeltramiRep j} {b : forms J star} {q : forms J id}
    (h : Semiharmonic P m b q) : Semiharmonic P m (hA.actForm b) (hA.actForm q) := by
  constructor
  · intro i z hz
    obtain ⟨d,hd,he⟩ := h.closed i z hz
    refine ⟨A i z d,hA.on_fixed_chern i z hz (m.v i) hd,?_⟩
    have hq := hA.on_dbar i z hz he
    rw [map_add,hA.higgs i z hz] at hq
    exact hq
  · intro i z hz
    have hb := hA.on_chern i z hz (h.gauge i z hz)
    rw [hA.bracket i z hz,hA.fixed_adj i z hz] at hb
    exact hb


/-- The induced operator on the *actual* semiharmonic triples acts
pointwise on the two adjoint coefficients. -/
def act (hA : MetricStabilizer P A) : Module.End ℂ (semiharmonicTriples P) where
  toFun u := ⟨(u.val.1,hA.actForm u.val.2.1,hA.actForm u.val.2.2),by
    obtain ⟨m,b,q,h,e⟩ := u.property
    exact ⟨m,_,_,hA.on_semi h,by rw [e]⟩⟩
  map_add' u v := by
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · funext i z
      exact map_add (A i z) _ _
    · funext i z
      exact map_add (A i z) _ _
  map_smul' c u := by
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · funext i z
      exact map_smul (A i z) c _
    · funext i z
      exact map_smul (A i z) c _

theorem gauge_map (u : semiharmonicTriples P)
    (hu : fromSemiharmonic P u ∈ jointGauges P) :
    fromSemiharmonic P (hA.act u) ∈ jointGauges P := by
  obtain ⟨V,s,hs⟩ := hu
  refine ⟨V,hA.actForm s,?_⟩
  intro i z hz
  obtain ⟨hm,hb,hq⟩ := hs i z hz
  refine ⟨hm,?_,?_⟩
  · have h := hA.on_dbar i z hz hb
    rw [map_sub,hA.bracket i z hz,hA.fixed_adj i z hz,map_smul,hA.fixed i z hz] at h
    exact h
  · have h := hA.on_fixed_chern i z hz (V.v i) hq
    rw [map_sub,hA.higgs i z hz] at h
    exact h

theorem joint_eq (u v : semiharmonicTriples P) (h : jointClass P u = jointClass P v) :
    jointClass P (hA.act u) = jointClass P (hA.act v) := by
  rw [← sub_eq_zero,← map_sub,← map_sub hA.act]
  rw [← sub_eq_zero,← map_sub] at h
  change (jointGauges P).mkQ (fromSemiharmonic P (hA.act (u-v))) = 0
  change (jointGauges P).mkQ (fromSemiharmonic P (u-v)) = 0 at h
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at h ⊢
  exact hA.gauge_map _ h

theorem base_fixed (u : semiharmonicTriples P) :
    basePart P (fromSemiharmonic P (hA.act u)) = basePart P (fromSemiharmonic P u) := rfl

theorem df_fixed (u : semiharmonicTriples P) :
    df P (jointClass P (hA.act u)) = df P (jointClass P u) := rfl

end MetricStabilizer


variable {Γ : Type*} [Group Γ]

/-- Identities for the adjoint coefficients of a group action in
holomorphic frames. Nothing is required outside a chart. -/
structure AdjointFamily (P : HiggsData J) (F : Γ → ι → ℂ → Module.End ℂ L) : Prop where
  symmetry : ∀ a, MetricStabilizer P (F a)
  one : ∀ i z, z ∈ (j.e i).target → ∀ v, F 1 i z v = v
  mul : ∀ a b i z, z ∈ (j.e i).target → ∀ v, F (a*b) i z v = F a i z (F b i z v)

namespace AdjointFamily

variable {F : Γ → ι → ℂ → Module.End ℂ L} (H : AdjointFamily P F)


open LinearizedHodge

theorem of_hol [T2Space X] [CompactSpace X] (C : HitchinConnection P D)
    (hst : ∀ s : Sec J, gaugeD P s = 0 → s = 0)
    (hol : ∀ a, HolIntertwiner P (F a))
    (lie : ∀ a i z, z ∈ (j.e i).target → ∀ u v, F a i z ⁅u,v⁆ = ⁅F a i z u,F a i z v⁆)
    (one : ∀ i z, z ∈ (j.e i).target → ∀ v, F 1 i z v = v)
    (mul : ∀ a b i z, z ∈ (j.e i).target → ∀ v, F (a*b) i z v = F a i z (F b i z v)) :
    AdjointFamily P F := by
  refine ⟨fun a => (hol a).rigid C hst ?_,one,mul⟩
  intro i z hz
  refine ⟨⟨?_,?_⟩,lie a i z hz⟩
  · have h : Function.LeftInverse (F a⁻¹ i z) (F a i z) := fun v => by
      rw [← mul a⁻¹ a i z hz,inv_mul_cancel,one i z hz]
    exact h.injective
  · exact fun v => ⟨F a⁻¹ i z v,by rw [← mul a a⁻¹ i z hz,mul_inv_cancel,one i z hz]⟩

theorem act_one (u : semiharmonicTriples P) : (H.symmetry 1).act u = u := by
  have eq {r : ℂ → ℂ} (v : forms J r) : (H.symmetry 1).actForm v = v := by
    apply Subtype.ext
    funext i z
    change F 1 i z (v.val i z) = _
    by_cases hz : z ∈ (j.e i).target
    · exact H.one i z hz _
    · rw [v.property.1 i z hz,map_zero]
  exact Subtype.ext (Prod.ext rfl (Prod.ext (eq _) (eq _)))

theorem act_mul (a b : Γ) (u : semiharmonicTriples P) :
    (H.symmetry (a*b)).act u = (H.symmetry a).act ((H.symmetry b).act u) := by
  have eq {r : ℂ → ℂ} (v : forms J r) :
      (H.symmetry (a*b)).actForm v = (H.symmetry a).actForm ((H.symmetry b).actForm v) := by
    apply Subtype.ext
    funext i z
    change F (a*b) i z (v.val i z) = F a i z (F b i z (v.val i z))
    by_cases hz : z ∈ (j.e i).target
    · exact H.mul a b i z hz _
    · rw [v.property.1 i z hz,map_zero,map_zero,map_zero]
  exact Subtype.ext (Prod.ext rfl (Prod.ext (eq _) (eq _)))

def τ (H : AdjointFamily P F) : Γ →* (semiharmonicTriples P ≃ₗ[ℂ] semiharmonicTriples P) where
  toFun a := LinearEquiv.ofLinearMap (H.symmetry a).act (H.symmetry a⁻¹).act
    (by ext u : 1; exact (H.act_mul a a⁻¹ u).symm.trans (by rw [mul_inv_cancel,H.act_one,LinearMap.id_apply]))
    (by ext u : 1; exact (H.act_mul a⁻¹ a u).symm.trans (by rw [inv_mul_cancel,H.act_one,LinearMap.id_apply]))
  map_one' := LinearEquiv.ext H.act_one
  map_mul' a b := LinearEquiv.ext (H.act_mul a b)

theorem τ_coeff (a : Γ) (u : semiharmonicTriples P) (i : ι) (z : ℂ) :
    (H.τ a u).val.1 = u.val.1 ∧
    (H.τ a u).val.2.1.val i z = F a i z (u.val.2.1.val i z) ∧
    (H.τ a u).val.2.2.val i z = F a i z (u.val.2.2.val i z) :=
  ⟨rfl,rfl,rfl⟩

theorem τ_normalized (b : BaseTangent j →ₗ[ℂ] baseForms j) :
    (∀ a u v, jointClass P u = jointClass P v →
      jointClass P (H.τ a u) = jointClass P (H.τ a v)) ∧
    (∀ a u, ((basePart P).comp (fromSemiharmonic P)) (H.τ a u) =
      ((basePart P).comp (fromSemiharmonic P)) u) ∧
    (∀ a u, (b.comp (df P)) (jointClass P (H.τ a u)) =
      (b.comp (df P)) (jointClass P u)) :=
  ⟨fun a => (H.symmetry a).joint_eq,fun _ _ => rfl,fun _ _ => rfl⟩

end AdjointFamily

end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
