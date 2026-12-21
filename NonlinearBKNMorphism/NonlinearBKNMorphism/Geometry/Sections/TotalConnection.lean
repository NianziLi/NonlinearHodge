import NonlinearBKNMorphism.Geometry.Sections.SectionChart

/-!
# The real connection determined by the two shifted splittings

Li–Sheng, §4. For a real tangent vector the correction to its horizontal
lift is the real vector underlying θ(v) + θbar(conj v). Its smoothness is
proved in local product coordinates, using the same smooth germ convention
as for almost Higgs fields. Neither the section nor a candidate total
connection enters the construction.
-/

noncomputable section

namespace NonlinearBKNMorphism.Sections

open TopologicalSpace
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

set_option maxHeartbeats 900000

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)
  (u : SmoothSection B V P.f)

open ComplexFiberBundle.Geometry.DolbeaultOperators
open Bundle Filter
open scoped Topology

variable (H : RealConnection B V P.f) (A : AlmostConnection P) (D : QuotientDbar P)
  (θ : AlmostHiggsField P)
  (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)

/-- Smoothness of the conjugate Higgs form on antiholomorphic base germs. -/
def SmoothConjugateField : Prop :=
  ∀ (a : X → antiSpace B) (x : X), SmoothBaseAt B V P.f (fun y => (a y).val) x →
    SmoothComplexAt B V (fun y => (θbar y (a y)).val) x

/-- The two vertical contributions to a real horizontal lift. -/
def realShift (x : X) : B →ₗ[ℝ] RealT B V x where
  toFun b := vr (θ.field x b).val + vr (θbar x (baseBar b)).val
  map_add' b c := by
    simp only [map_add, Submodule.coe_add, vr_add]
    abel
  map_smul' a b := by
    have hs : a • b = (a : ℂ) • b := by
      exact RCLike.real_smul_eq_coe_smul (K := ℂ) a b
    rw [hs, map_smul, map_smulₛₗ, map_smul]
    change vr ((a : ℂ) • (θ.field x b).val) +
      vr ((starRingEnd ℂ (a : ℂ)) • (θbar x (baseBar b)).val) = a • _
    rw [vr_smul, vr_smul, Complex.conj_ofReal, Complex.ofReal_re, Complex.ofReal_im,
      zero_smul, zero_smul, sub_zero, sub_zero, smul_add]

theorem realShift_vertical (x : X) (b : B) :
    bundleD (B := B) (V := V) P.f x (realShift P θ θbar x b) = 0 := by
  have hv (a : P.T10 x) : bundleD (B := B) (V := V) P.f x (vr a.val) = 0 := by
    obtain ⟨k, hk⟩ := a.property
    rw [hk]
    exact k.property
  change bundleD (B := B) (V := V) P.f x
    (vr (θ.field x b).val + vr (θbar x (baseBar b)).val) = 0
  rw [map_add, hv, hv, zero_add]

private theorem shift_column (hs : SmoothConjugateField P θbar)
    (p : ProductPatch P) (x : X) (hx : x ∈ p.c.source) (b : B) :
    SmoothTangentAt B V (fun y => realShift P θ θbar y (p.baseD y b)) x := by
  have hb := p.smoothPulledBase hx b
  have ha : SmoothBaseAt B V P.f (fun y => incl10 (p.baseD y b)) x := by
    obtain ⟨s, hxs, hr, hi⟩ := hb
    refine ⟨s, hxs, hr, ?_⟩
    change ContMDiffAt _ _ _ (fun y => inChartD ℂ (chartAt B s) (P.f y)
      (-(Complex.I • p.baseD y b))) _
    simp only [map_neg]
    exact hi.neg
  have h₁ := (θ.smooth (fun y => p.baseD y b) x ha).1
  have h₂ := (hs (fun y => baseBar (p.baseD y b)) x hb).1
  unfold SmoothTangentAt at *
  change ContMDiffAt _ _ _ (fun y => chartD B V x y
    (vr (θ.field y (p.baseD y b)).val + vr (θbar y (baseBar (p.baseD y b))).val)) _
  simp only [map_add]
  exact h₁.add h₂

local notation "TX" => TangentBundle 𝓘(ℝ, B × V) X
local notation "IX" => 𝓘(ℝ, B × V)
local notation "IT" => (ModelWithCorners.prod IX IX)

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [FiniteDimensional ℝ V] [T2Space X] [SecondCountableTopology X] in
private theorem chart_eval (x y : X) (hy : y ∈ (chartAt (B × V) x).source)
    (a : RealT B V y) :
    (trivializationAt (B × V) (TangentSpace IX) x (⟨y, a⟩ : TX)).2 = chartD B V x y a := by
  have hm : y ∈ (trivializationAt (B × V) (TangentSpace IX) x).baseSet := hy
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hm,
    TangentBundle.continuousLinearMapAt_trivializationAt hy]
  rfl

private def patchVelocity (p : ProductPatch P) (t : TX) : B × V :=
  mfderiv IX IX p.c t.1 t.2

private theorem patchVelocity_smooth (p : ProductPatch P) (t : TX) (h : t.1 ∈ p.c.source) :
    ContMDiffAt IT IX ∞ (patchVelocity P p) t := by
  have hd := p.forward.contMDiffAt (p.c.open_source.mem_nhds h)
  have htg := hd.contMDiffAt_tangentMap (X := t) (m := ∞) (by simp)
  have he := (contMDiffAt_totalSpace_iff.mp htg).2
  simpa only [trivializationAt_model_space_apply] using! he

private theorem patchVelocity_proj (p : ProductPatch P) (t : TX) (h : t.1 ∈ p.c.source) :
    bundleD (B := B) (V := V) P.f t.1 t.2 = p.baseD t.1 (patchVelocity P p t).1 := by
  have hd := (p.forward.contMDiffAt (p.c.open_source.mem_nhds h)).mdifferentiableAt (by simp)
  have hg := (p.backward.contMDiffAt
    (p.c.open_target.mem_nhds (p.c.map_source h))).mdifferentiableAt (by simp)
  have he : p.c.symm ∘ p.c =ᶠ[𝓝 t.1] id := by
    filter_upwards [p.c.open_source.mem_nhds h] with y hy
    exact p.c.left_inv hy
  have e := (he.mfderiv_eq (I := IX) (I' := IX))
  rw [mfderiv_comp t.1 hg hd, mfderiv_id] at e
  have hv : p.invD t.1 (patchVelocity P p t) = t.2 := DFunLike.congr_fun e t.2
  exact (congrArg (bundleD (B := B) (V := V) P.f t.1) hv.symm).trans (p.projection h _)


private theorem smooth_shift_eval (hs : SmoothConjugateField P θbar) (t : TX) :
    ContMDiffAt IT IX ∞
      (fun q : TX => chartD B V t.1 q.1
        (realShift P θ θbar q.1 (bundleD (B := B) (V := V) P.f q.1 q.2))) t := by
  let : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  obtain ⟨p, hp⟩ := ProductPatch.existsAt P t.1
  let e := Module.finBasis ℝ B
  have hπ : ContMDiffAt IT IX ∞ (fun q : TX => q.1) t :=
    contMDiffAt_proj (TangentSpace IX)
  have hsmooth (b : B) :
      ContMDiffAt IT IX ∞
        (fun q : TX => chartD B V t.1 q.1 (realShift P θ θbar q.1 (p.baseD q.1 b))) t :=
    (shift_column P θ θbar hs p t.1 hp b).comp t hπ
  let v (q : TX) := (patchVelocity P p q).1
  have hv : ContMDiffAt IT 𝓘(ℝ, B) ∞ v t :=
    (ContinuousLinearMap.fst ℝ B V).contMDiff.contMDiffAt.comp t (patchVelocity_smooth P p t hp)
  have hc (i : Fin (Module.finrank ℝ B)) :
      ContMDiffAt IT 𝓘(ℝ) ∞ (fun q : TX => e.repr (v q) i) t :=
    (LinearMap.toContinuousLinearMap (e.coord i)).contMDiff.contMDiffAt.comp t hv
  let col (i : Fin (Module.finrank ℝ B)) (q : TX) :=
    (e.repr (v q) i) • chartD B V t.1 q.1 (realShift P θ θbar q.1 (p.baseD q.1 (e i)))
  have hsum : ContMDiffAt IT IX ∞ (fun q : TX => ∑ i, col i q) t :=
    contMDiffAt_finsetSum (f := col) fun i _ => (hc i).smul (hsmooth (e i))
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hπ.continuousAt.preimage_mem_nhds (p.c.open_source.mem_nhds hp)] with q hq
  have hvq : bundleD (B := B) (V := V) P.f q.1 q.2 =
      (p.baseD q.1).restrictScalars ℝ (v q) := patchVelocity_proj P p q hq
  rw [hvq]
  conv_lhs => rw [← e.sum_repr (v q)]
  simp only [map_sum, map_smul, col, LinearMap.restrictScalars_apply]

/-- The real lift H + θ + θbar. Smoothness follows by expanding in a
local base frame and subtracting the correction from the old projection. -/
def totalConnection (hs : SmoothConjugateField P θbar) : RealConnection B V P.f where
  smoothProjection := P.smooth
  lift x := H.lift x + realShift P θ θbar x
  right x b := by
    rw [LinearMap.add_apply, map_add, H.right, realShift_vertical, add_zero]
  smooth := by
    intro t
    have hh := contMDiffAt_totalSpace_iff.mp (H.smooth t)
    apply contMDiffAt_totalSpace_iff.mpr
    refine ⟨hh.1, ?_⟩
    have hπ : ContMDiffAt IT IX ∞ (fun q : TX => q.1) t :=
      contMDiffAt_proj (TangentSpace IX)
    apply (hh.2.sub (smooth_shift_eval P θ θbar hs t)).congr_of_eventuallyEq
    filter_upwards [hπ.continuousAt.preimage_mem_nhds
      ((chartAt (B × V) t.1).open_source.mem_nhds (mem_chart_source _ _))] with q hq
    rw [chart_eval t.1 q.1 hq, chart_eval t.1 q.1 hq, LinearMap.add_apply,
      ← sub_sub, map_sub]


/-- Evaluation on i b distinguishes the two summands in the shift. -/
theorem realShift_I (x : X) (b : B) :
    realShift P θ θbar x (Complex.I • b) =
      -vi (θ.field x b).val + vi (θbar x (baseBar b)).val := by
  change vr (θ.field x (Complex.I • b)).val +
      vr (θbar x (baseBar (Complex.I • b))).val = _
  rw [map_smul, map_smulₛₗ, map_smul]
  change vr (Complex.I • (θ.field x b).val) +
    vr ((starRingEnd ℂ Complex.I) • (θbar x (baseBar b)).val) = _
  rw [Complex.conj_I, neg_smul, vr_neg, vr_smul, vr_smul, Complex.I_re,
    Complex.I_im, zero_smul, zero_smul, one_smul, one_smul, zero_sub, zero_sub, neg_neg]

theorem realShift10 (x : X) (b : B) :
    cMap (realShift P θ θbar x) (incl10 b) =
      (θ.field x b).val + barV (θbar x (baseBar b)).val := by
  apply vec_ext
  · rfl
  · change realShift P θ θbar x (-(Complex.I • b)) =
      vi (θ.field x b).val + -vi (θbar x (baseBar b)).val
    rw [map_neg, realShift_I]
    abel

theorem realShift01 (x : X) (b : B) :
    cMap (realShift P θ θbar x) (incl01 b) =
      (θbar x (baseBar b)).val + barV (θ.field x b).val := by
  apply vec_ext
  · exact add_comm _ _
  · exact (realShift_I P θ θbar x b).trans (add_comm _ _)

private theorem totalConnection_complex (hs : SmoothConjugateField P θbar)
    (x : X) (a : CVec B) :
    cMap ((totalConnection P H θ θbar hs).lift x) a =
      cMap (H.lift x) a + cMap (realShift P θ θbar x) a := rfl

private theorem bar_class_zero (x : X) (a : P.T10 x) :
    (P.T01 x).mkQ (barV a.val) = 0 := by
  change barV a.val ∈ LinearMap.ker (P.T01 x).mkQ
  rw [Submodule.ker_mkQ]
  exact (P.conjugate_mem x a.val).mp a.property

/-- Both quotient splittings of the total connection, proved from the
original connection and the smooth Higgs fields. -/
theorem totalConnection_spec (hs : SmoothConjugateField P θbar)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D) :
    IsTotalConnection P A D θ θbar (totalConnection P H θ θbar hs) := by
  constructor
  · intro x b
    rw [totalConnection_complex, realShift10, map_add, map_add, bar_class_zero,
      add_zero, hA]
    rfl
  · intro x a
    obtain ⟨b, rfl⟩ := baseBar_surjective a
    rw [totalConnection_complex, map_add, hD]
    change _ + (P.T01 x).mkQ (cMap (realShift P θ θbar x) (incl01 b)) = _
    rw [realShift01, map_add, bar_class_zero, add_zero]
    rfl

/-- Two real connections with the same pair of quotient splittings coincide.
The proof uses the disjointness of the two vertical types. -/
theorem totalConnection_unique {K L : RealConnection B V P.f}
    (hK : IsTotalConnection P A D θ θbar K) (hL : IsTotalConnection P A D θ θbar L) :
    K = L := by
  have he : K.lift = L.lift := by
    funext x
    apply LinearMap.ext
    intro b
    have h₁ := (hK.1 x b).trans (hL.1 x b).symm
    have h₂ := (hK.2 x (baseBar b)).trans (hL.2 x (baseBar b)).symm
    let r := cMap (K.lift x) (incl10 b) - cMap (L.lift x) (incl10 b)
    have h : r ∈ P.T01 x := (quotient_eq_iff _ _ _).mp h₁
    have hc : barV r ∈ P.T01 x := by
      unfold r
      rw [barV_sub, ← cMap_barV, ← cMap_barV]
      have hb : barV (incl10 b) = (baseBar b).val := by
        apply vec_ext
        · rfl
        · exact neg_neg (Complex.I • b)
      rw [hb]
      exact (quotient_eq_iff _ _ _).mp h₂
    have hz := P.intersection_zero x r ((P.conjugate_mem x r).mpr hc) h
    exact sub_eq_zero.mp (congrArg vr hz)
  cases K
  cases L
  cases he
  rfl

theorem existsUnique_totalConnection (hs : SmoothConjugateField P θbar)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D) :
    ∃! K, IsTotalConnection P A D θ θbar K := by
  have h := totalConnection_spec P H A D θ θbar hs hA hD
  exact ⟨totalConnection P H θ θbar hs, h, fun _ hk =>
    totalConnection_unique P A D θ θbar hk h⟩

/-- The derivative for the new connection is the original derivative minus
the real shift, as an equality of vectors in the true tangent space. -/
theorem realDerivative_total (hs : SmoothConjugateField P θbar) (s : S) (b : B) :
    (realDerivative u (totalConnection P H θ θbar hs) s b).val =
      (realDerivative u H s b).val - realShift P θ θbar (u.map s) b := by
  rw [realDerivative_apply, realDerivative_apply, sub_sub]
  rfl

theorem flat_total_iff (hs : SmoothConjugateField P θbar)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D) :
    IsFlat u (totalConnection P H θ θbar hs) ↔
      (∀ s, partialOp P u A s = higgsRestriction P u θ s) ∧
      (∀ s, dbar P u D s = θbar (u.map s)) :=
  flat_iff_components P u A D θ θbar (totalConnection_spec P H A D θ θbar hs hA hD)

end NonlinearBKNMorphism.Sections
