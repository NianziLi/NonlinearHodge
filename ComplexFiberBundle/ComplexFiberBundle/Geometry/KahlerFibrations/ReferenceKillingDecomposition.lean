import ComplexFiberBundle.Geometry.KahlerFibrations.RealSliceKillingJets
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Choose

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold BigOperators
open NzLean.HolomorphicConnections.RealBundleTransport
open ComplexFiberBundle.Geometry.ParallelTransport
namespace ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u w
variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S} {P : ComplexBundle n m Y f}
  {M : FiberMetric P} {d : DbarCoefficients n m S Y}
  {o c : S} {U : CoordinateBall n c}


/-- Observations on all charts of a subset of the reference fibre. -/
abbrev Tests (P : ComplexBundle n m Y f) (C : Set (FiberAt f o)) :=
  {a : (S × Y) × FiberAt f o // a.2 ∈ C ∧ a.2.val ∈ (P.chart a.1).source}

private def atPoint (M : FiberMetric P) (j : S × Y) (x : FiberAt f o) :
    realFields M o →ₗ[ℝ] Coord m :=
  (LinearMap.proj x).comp ((LinearMap.proj j).comp (realFields M o).subtype)

/-- Complexification means the image under (v,w) ↦ v + Jw. -/
def spanMap (M : FiberMetric P) (C : Set (FiberAt f o)) :
    (realFields M o × realFields M o) →ₗ[ℝ] (Tests P C → Coord m) :=
  LinearMap.pi fun a =>
    let ev := atPoint M a.val.1 a.val.2
    let J := P.J a.val.1 (P.chart a.val.1 a.val.2.val)
    ev.comp (LinearMap.fst ℝ _ _) +
      J.toLinearMap.comp (ev.comp (LinearMap.snd ℝ _ _))

private lemma splitRange {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (L : A →ₗ[ℝ] B) :
    ∃ R : LinearMap.range L →ₗ[ℝ] A, ∀ w, L (R w) = w.val := by
  classical
  let e := Module.Free.chooseBasis ℝ (LinearMap.range L)
  have hx : ∀ i, ∃ u, L u = (e i).val := fun i => (e i).property
  choose u hu using hx
  let R := e.constr ℝ u
  have he : L.comp R = (LinearMap.range L).subtype := by
    apply e.ext
    intro i
    change L (e.constr ℝ u (e i)) = (e i).val
    rw [e.constr_basis]
    exact hu i
  exact ⟨R,fun w => congrArg (fun f : LinearMap.range L →ₗ[ℝ] B => f w) he⟩

theorem spanFinite (M : FiberMetric P) (x : FiberAt f o) :
    FiniteDimensional ℝ (LinearMap.range (spanMap M (connectedComponent x))) := by
  let K := realFields M o
  let L := spanMap M (connectedComponent x)
  obtain ⟨R,hR⟩ := splitRange L
  obtain ⟨j,hj⟩ := P.covers x.val
  let J : (K × K) →ₗ[ℝ] (KillingJet (Coord m) × KillingJet (Coord m)) :=
    ((jetAt M x j hj).comp (LinearMap.fst ℝ K K)).prod
      ((jetAt M x j hj).comp (LinearMap.snd ℝ K K))
  have hker (q : K × K) (hq : J q = 0) : L q = 0 := by
    have hv : jetAt M x j hj q.1 = 0 := congrArg Prod.fst hq
    have hw : jetAt M x j hj q.2 = 0 := congrArg Prod.snd hq
    funext y
    obtain ⟨⟨i,z⟩,hz,hi⟩ := y
    change q.1.val i z + P.J i (P.chart i z.val) (q.2.val i z) = 0
    rw [jetVanish q.1 x j hj hv z hz i hi,jetVanish q.2 x j hj hw z hz i hi,
      map_zero,add_zero]
  have hinj : Function.Injective (J.comp R) := by
    intro v w he
    have hj' : J (R v - R w) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr he
    have hl := hker _ hj'
    rw [map_sub,hR v,hR w] at hl
    exact Subtype.ext (sub_eq_zero.mp hl)
  exact FiniteDimensional.of_injective (J.comp R) hinj

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

private theorem scalarSmooth {C : Type*} {L : Submodule ℝ (C → Coord m)}
    [FiniteDimensional ℝ L] {t : Q → L} {p : Q}
    (ht : ∀ y, ContDiffAt ℝ ∞ (fun q => (t q).val y) p)
    (l : Module.Dual ℝ L) : ContDiffAt ℝ ∞ (fun q => l (t q)) p := by
  let test (j : C × (Coord m →L[ℝ] ℝ)) : Module.Dual ℝ L :=
    j.2.toLinearMap.comp ((LinearMap.proj j.1).comp L.subtype)
  have sep : ∀ w : L, (∀ j, test j w = 0) → w = 0 := by
    intro w h
    apply Subtype.ext
    funext y
    change w.val y = 0
    apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
    intro l
    exact h (y, LinearMap.toContinuousLinearMap l)
  let good : Submodule ℝ (Module.Dual ℝ L) :=
    { carrier := {l | ContDiffAt ℝ ∞ (fun q => l (t q)) p}
      zero_mem' := (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Q => (0 : ℝ)) p)
      add_mem' := by
        intro a b ha hb
        change ContDiffAt ℝ ∞ (fun q => a (t q)) p at ha
        change ContDiffAt ℝ ∞ (fun q => b (t q)) p at hb
        exact ha.add hb
      smul_mem' := by
        intro c a h
        change ContDiffAt ℝ ∞ (fun q => a (t q)) p at h
        exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Q => c) p).smul h }
  have htest : Submodule.span ℝ (Set.range test) ≤ good := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact j.2.contDiff.contDiffAt.comp p (ht j.1)
  apply htest
  apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
  intro a ha
  have h : a = 0 := sep a (fun i => ((Submodule.mem_iInf _).mp ha i : _))
  rw [h]
  exact map_zero l

private theorem fixedSmooth (W : realFields M o)
    (j : S × Y) (x : Q → FiberAt f o) (p : Q)
    (hx : Plot P (fun q => (x q).val) p) (hj : (x p).val ∈ (P.chart j).source) :
    ContDiffAt ℝ ∞ (fun q => W.val j (x q)) p := by
  have hs := (realSpec W j (x p) hj).2.1
  have h := hs.comp p (hx.2 j hj).snd
  have ht : ContinuousAt x p := tendsto_subtype_rng.2 hx.1
  apply h.congr_of_eventuallyEq
  filter_upwards [ht.eventually (readNear P j (x p) hj).2] with q hq
  exact congrArg (W.val j) hq.2.symm

private theorem varySmooth {C : Type*} {L : Submodule ℝ (C → Coord m)}
    [FiniteDimensional ℝ L] {t : Q → L} {p : Q}
    (ht : ∀ y, ContDiffAt ℝ ∞ (fun q => (t q).val y) p)
    (R : L →ₗ[ℝ] realFields M o)
    (j : S × Y) (x : Q → FiberAt f o)
    (hx : Plot P (fun q => (x q).val) p) (hj : (x p).val ∈ (P.chart j).source) :
    ContDiffAt ℝ ∞ (fun q => (R (t q)).val j (x q)) p := by
  classical
  let b := Module.finBasis ℝ L
  let term (i : Fin (Module.finrank ℝ L)) (q : Q) :=
    b.repr (t q) i • (R (b i)).val j (x q)
  have eq : (fun q => (R (t q)).val j (x q)) = fun q => ∑ i, term i q := by
    funext q
    let A := (atPoint M j (x q)).comp R
    have h := congrArg (fun w : L => A w) (b.sum_repr (t q))
    simp only [map_sum,map_smul] at h
    exact h.symm
  have hs (i : Fin (Module.finrank ℝ L)) : ContDiffAt ℝ ∞ (term i) p :=
    (scalarSmooth ht (b.coord i)).smul (fixedSmooth (R (b i)) j x p hx hj)
  have hsum (s : Finset (Fin (Module.finrank ℝ L))) :
      ContDiffAt ℝ ∞ (fun q => ∑ i ∈ s, term i q) p := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact contDiffAt_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hs i).add ih
  rw [eq]
  exact hsum Finset.univ

/-- The vertical coefficients are real-linear in the real base tangent.
Only smoothness of each scalar evaluation against a fixed fibre point is used. -/
abbrev Coeff (f : X → S) (o : S) (U : CoordinateBall n c)
    (Y : Type u) (m : ℕ) :=
  U.coord.source → S × Y → FiberAt f o → Coord n →L[ℝ] Coord m

structure SpanForm (M : FiberMetric P) (U : CoordinateBall n c)
    (B : Coeff f o U Y m) : Prop where
  smooth : ∀ (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q],
    ∀ (s : Q → U.coord.source) (u : Q → Coord n) (z : Q) (j : S × Y) (x : FiberAt f o),
    ContDiffAt ℝ ∞ (fun t => U.coord (s t).val) z → ContDiffAt ℝ ∞ u z →
    x.val ∈ (P.chart j).source → ContDiffAt ℝ ∞ (fun t => B (s t) j x (u t)) z
  anti : ∀ a u j x, x.val ∈ (P.chart j).source →
    B a j x (Complex.I • u) = -P.J j (P.chart j x.val) (B a j x u)
  span : ∀ a u, ∃ v w : realFields M o, ∀ j x, x.val ∈ (P.chart j).source →
    B a j x u = v.val j x + P.J j (P.chart j x.val) (w.val j x)

def LiftSmooth (M : FiberMetric P) (U : CoordinateBall n c)
    (W : U.coord.source → Coord n →ₗ[ℝ] realFields M o) : Prop :=
  ∀ (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q],
    ∀ (s : Q → U.coord.source) (x : Q → FiberAt f o) (u : Q → Coord n)
      (z : Q) (j : S × Y),
    ContDiffAt ℝ ∞ (fun t => U.coord (s t).val) z →
    Plot P (fun t => (x t).val) z → ContDiffAt ℝ ∞ u z →
    (x z).val ∈ (P.chart j).source →
    ContDiffAt ℝ ∞ (fun t => (W (s t) (u t)).val j (x t)) z

variable {B : Coeff f o U Y m}

private theorem liftComponent (h : SpanForm M U B) (x : FiberAt f o) :
    ∃ L K : U.coord.source → Coord n →ₗ[ℝ] realFields M o,
      LiftSmooth M U L ∧ LiftSmooth M U K ∧
      ∀ a u j y, y ∈ connectedComponent x → y.val ∈ (P.chart j).source →
        B a j y u = (L a u).val j y + P.J j (P.chart j y.val) ((K a u).val j y) := by
  let C := connectedComponent x
  let A := spanMap M C
  let D := LinearMap.range A
  let _ : FiniteDimensional ℝ D := spanFinite M x
  obtain ⟨R,hR⟩ := splitRange A
  let eval (a : U.coord.source) : Coord n →ₗ[ℝ] (Tests P C → Coord m) :=
    LinearMap.pi fun z => (B a z.val.1 z.val.2).toLinearMap
  have hm : ∀ a u, eval a u ∈ D := by
    intro a u
    obtain ⟨v,w,hvw⟩ := h.span a u
    refine ⟨(v,w),?_⟩
    funext z
    exact (hvw z.val.1 z.val.2 z.property.2).symm
  let t (a : U.coord.source) : Coord n →ₗ[ℝ] D := (eval a).codRestrict D (hm a)
  let L := (LinearMap.fst ℝ _ _).comp R
  let K := (LinearMap.snd ℝ _ _).comp R
  have sm (l : D →ₗ[ℝ] realFields M o) : LiftSmooth M U (fun a => l.comp (t a)) := by
    intro Q _ _ s y u p j hs hy hu hj
    let z := fun q => t (s q) (u q)
    have ht : ∀ i, ContDiffAt ℝ ∞ (fun q => (z q).val i) p := by
      intro i
      exact h.smooth Q s u p i.val.1 i.val.2 hs hu i.property.2
    exact varySmooth ht l j y hy hj
  refine ⟨fun a => L.comp (t a),fun a => K.comp (t a),sm L,sm K,?_⟩
  intro a u j y hy hj
  exact (congrFun (hR (t a u)) (⟨(j,y),hy,hj⟩ : Tests P C)).symm

/-- Choose a real horizontal field whose anti-linear projection is B.
A linear section of the span is not required to commute with J. The
correction L(u)-K(iu) removes its unwanted complex-linear part. -/
private theorem correctComponent (h : SpanForm M U B) (x : FiberAt f o) :
    ∃ W : U.coord.source → Coord n →ₗ[ℝ] realFields M o,
      LiftSmooth M U W ∧
      ∀ a u j y, y ∈ connectedComponent x → y.val ∈ (P.chart j).source →
        B a j y u = (W a ((2 : ℝ)⁻¹ • u)).val j y +
          P.J j (P.chart j y.val) ((W a ((2 : ℝ)⁻¹ • (Complex.I • u))).val j y) := by
  obtain ⟨L,K,hl,hk,he⟩ := liftComponent h x
  let I : Coord n →ₗ[ℝ] Coord n :=
    { toFun := fun u => Complex.I • u
      map_add' := fun _ _ => smul_add _ _ _
      map_smul' := fun r u => smul_comm Complex.I r u }
  let W := fun a => L a - (K a).comp I
  refine ⟨W,?_,?_⟩
  · intro Q _ _ s y u p j hs hy hu hj
    have hI := I.toContinuousLinearMap.contDiff.contDiffAt.comp p hu
    exact (hl Q s y u p j hs hy hu hj).sub (hk Q s y (fun q => I (u q)) p j hs hy hI hj)
  · intro a u j y hy hj
    let J := P.J j (P.chart j y.val)
    have hb : J (B a j y (Complex.I • u)) = B a j y u := by
      rw [h.anti a u j y hj,map_neg]
      exact (congrArg Neg.neg (P.square_J j _ ((P.chart j).map_source hj)
        (B a j y u))).trans (neg_neg _)
    have hI : I (Complex.I • u) = -u := by
      change Complex.I • (Complex.I • u) = -u
      rw [smul_smul,Complex.I_mul_I,neg_one_smul]
    have h1 : (W a u).val j y + J ((W a (Complex.I • u)).val j y) =
        B a j y u + J (B a j y (Complex.I • u)) := by
      rw [he a u j y hy hj,he a (Complex.I • u) j y hy hj]
      change (L a u).val j y - (K a (Complex.I • u)).val j y +
        J ((L a (Complex.I • u)).val j y - (K a (I (Complex.I • u))).val j y) =
        (L a u).val j y + J ((K a u).val j y) +
          J ((L a (Complex.I • u)).val j y + J ((K a (Complex.I • u)).val j y))
      rw [hI,map_neg,map_sub,map_add]
      have hjj : J (J ((K a (Complex.I • u)).val j y)) =
          -(K a (Complex.I • u)).val j y := P.square_J j _ ((P.chart j).map_source hj) _
      rw [hjj]
      change (L a u).val j y - (K a (Complex.I • u)).val j y +
        (J ((L a (Complex.I • u)).val j y) - J (-(K a u).val j y)) = _
      rw [map_neg]
      abel
    rw [hb,← two_smul ℝ] at h1
    rw [map_smul (W a),map_smul (W a)]
    change B a j y u = (2 : ℝ)⁻¹ • (W a u).val j y +
      J ((2 : ℝ)⁻¹ • (W a (Complex.I • u)).val j y)
    rw [map_smul,← smul_add,h1,inv_smul_smul₀ (two_ne_zero : (2 : ℝ) ≠ 0)]

/-- Smooth decomposition on all connected components of an arbitrary
reference fibre. The span hypothesis is pointwise in the base and tangent
argument. No jointly smooth pair of witnesses is assumed. -/
theorem smoothReferenceDecomposition (h : SpanForm M U B) :
    ∃ V : Coeff f o U Y m,
      SmoothReferenceLift P U V ∧
      (∀ a u, InfinitesimalUnitary M (fun j x => V a j x u)) ∧
      ∀ a u j x, x.val ∈ (P.chart j).source →
        B a j x u = V a j x ((2 : ℝ)⁻¹ • u) +
          P.J j (P.chart j x.val) (V a j x ((2 : ℝ)⁻¹ • (Complex.I • u))) := by
  classical
  let C := Set.range (fun x : FiberAt f o => connectedComponent x)
  let idx : FiberAt f o → C := fun x => ⟨connectedComponent x,x,rfl⟩
  have near (x : FiberAt f o) : ∀ᶠ y in 𝓝 x, idx y = idx x := by
    filter_upwards [componentNear P x] with y hy
    exact Subtype.ext (connectedComponent_eq hy).symm
  have get (i : C) : ∃ W : U.coord.source → Coord n →ₗ[ℝ] realFields M o,
      LiftSmooth M U W ∧
      ∀ a u j y, y ∈ i.val → y.val ∈ (P.chart j).source →
        B a j y u = (W a ((2 : ℝ)⁻¹ • u)).val j y +
          P.J j (P.chart j y.val) ((W a ((2 : ℝ)⁻¹ • (Complex.I • u))).val j y) := by
    obtain ⟨i,x,rfl⟩ := i
    exact correctComponent h x
  choose W hW using get
  let V : Coeff f o U Y m :=
    fun a j x => ((atPoint M j x).comp (W (idx x) a)).toContinuousLinearMap
  refine ⟨V,?_,?_,?_⟩
  · intro Q _ _ s x u p j hs hx hu hj
    have h₀ := (hW (idx (x p))).1 Q s x u p j hs hx hu hj
    have hc : ContinuousAt x p := tendsto_subtype_rng.2 hx.1
    apply h₀.congr_of_eventuallyEq
    filter_upwards [hc.eventually (near (x p))] with q hq
    change (W (idx (x q)) (s q) (u q)).val j (x q) = _
    rw [hq]
  · intro a u j x hx
    obtain ⟨he,hs,hk⟩ := realSpec (W (idx x) a u) j x hx
    have hsl : ContinuousAt (slice P x j) (P.chart j x.val).2 :=
      tendsto_subtype_rng.2 (sliceSmooth P x j hx _ ((P.chart j).map_source hx)).1
    have hn : ∀ᶠ z in 𝓝 (P.chart j x.val).2, idx (slice P x j z) = idx x := by
      have h₀ := hsl.eventually (near (slice P x j (P.chart j x.val).2))
      rw [sliceCenter P x j hx] at h₀
      exact h₀
    have eq : (fun z => V a j (slice P x j z) u) =ᶠ[𝓝 (P.chart j x.val).2]
        fun z => (W (idx x) a u).val j (slice P x j z) := by
      filter_upwards [hn] with z hz
      change (W (idx (slice P x j z)) a u).val j (slice P x j z) = _
      rw [hz]
    refine ⟨he,hs.congr_of_eventuallyEq eq,?_⟩
    intro v w
    rw [eq.self_of_nhds,eq.fderiv_eq]
    exact hk v w
  · intro a u j x hx
    exact (hW (idx x)).2 a u j x mem_connectedComponent hx

end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving
end
