import NonlinearBKNMorphism.Geometry.Correspondence.SourceVolume

/-!
# The combined graph degree as a sum of exterior integrals

We use the top exterior power of the source form for the measure. The
two differential corrections are expressed with the projected vertical
forms, with reversed slots for the antiholomorphic component. The Higgs
correction has the separate dimension factor in Definition 5.22.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs

noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}

open MeasureTheory Coupling Transgression

open Sections SmoothMorphism
open NzLean.DifferentialGeometry.Definition216
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators

namespace GraphChart

variable {I : TotalJ P} {F : SmoothMorphism P Q} {E : X → Type*} {n : ℕ}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    (C : GraphChart F I E n) [∀ x, (C.tangent x).HasOrthogonalProjection]
    (K : TotalJ Q) (θ : HiggsTensor P) (η : HiggsTensor Q) (H : Horizontal P) (G : Horizontal Q)

/-- Pull back the product form by the actual graph differential. -/
def graphPull (F : SmoothMorphism P Q)
    (A : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)
    (D : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ)
    (x : X) (v w : RealT B V x) : ℝ :=
  ambientForm A D F x (graphVector F x v) (graphVector F x w)

def basePull (P : ComplexFiberBundleOver B V X S Y)
    (ζ₁ ζ₂ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ) (x : X) (v w : RealT B V x) : ℝ :=
  let df := bundleD (B := B) (V := V) P.f x
  (ζ₁ (P.f x) + ζ₂ (P.f x)) (df v) (df w)

/-- The real two-form of the projected (1,0) differential. -/
def partialForm (x : X) (v w : RealT B V x) : ℝ :=
  (inner ℂ ((C.tangent x).starProjection (C.pMap θ η H G x v))
    ((C.tangent x).starProjection (C.pMap θ η H G x w))).im

/-- For the (0,1) differential the order of the two arguments is reversed. -/
def dbarForm (x : X) (v w : RealT B V x) : ℝ :=
  (inner ℂ ((C.tangent x).starProjection (C.qMap K x w))
    ((C.tangent x).starProjection (C.qMap K x v))).im

theorem partialForm_diag (x : X) (v : RealT B V x) :
    C.partialForm θ η H G x v (I.J x v) =
      ‖(C.tangent x).starProjection (C.pMap θ η H G x v)‖ ^ 2 := by
  rw [partialForm, pMap_rotate, map_smul, inner_smul_right]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]

theorem dbarForm_diag (x : X) (v : RealT B V x) :
    C.dbarForm K x v (I.J x v) =
      ‖(C.tangent x).starProjection (C.qMap K x v)‖ ^ 2 := by
  rw [dbarForm, qMap_rotate, map_neg, map_smul, inner_neg_left, inner_smul_left]
  rw [Complex.conj_I, neg_mul, neg_neg]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]

def projectedTrace (L : (x : X) → RealT B V x →ₗ[ℝ] E x) (x : X) : ℝ :=
  ∑ i, ‖(C.tangent x).starProjection (L x (C.frame x i))‖ ^ 2

def higgsCorrection : X → ℝ :=
  C.projectedTrace (C.tMap θ η) - C.projectedTrace (C.bMap K H G)

theorem tangentialTrace_split (x : X) :
    C.tangentialTrace K θ η H G x =
      -C.projectedTrace (C.pMap θ η H G) x + C.projectedTrace (C.qMap K) x +
        C.higgsCorrection K θ η H G x := by
  simp only [tangentialTrace, higgsCorrection, projectedTrace, Pi.sub_apply,
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => C.correction_maps K θ η H G x (C.frame x i)

variable {K θ η H G} {g : GraphMetric P Q I} (u : C.IsUnitaryFor g)
    (cm : ContinuousForm (B × V) (fun x => (g.source x).realPart))
    {A : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ}
    {D : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ}
    (r : ContinuousData I θ H A) (s : ContinuousData K η G D)
    (res : ∀ x (a b : verticalSpace B V P.f x), A x a.val b.val = ((g.first x).form a b).im)
    (res' : ∀ z (a b : verticalSpace B W Q.f z), D z a.val b.val = ((g.second z).form a b).im)

include u cm r s res res' in
theorem continuous_projectedTrace {L : (x : X) → RealT B V x →ₗ[ℝ] E x}
    (t : C.ContinuousTests H L)
    (rot : ∀ x v, ‖(C.tangent x).starProjection (L x (I.J x v))‖ =
      ‖(C.tangent x).starProjection (L x v)‖) : Continuous (C.projectedTrace L) := by
  have h := C.continuous_diagonal u cm (fun x => C.projectionForm x (L x))
    (fun x v => by rw [projectionForm_diag, projectionForm_diag, rot])
    (fun _ _ _ ha hb => C.continuous_mixed u cm r s res res' t t ha hb)
  simp only [projectionForm_diag] at h
  exact h

include u cm r s res res' in
theorem projected_continuity :
    Continuous (C.projectedTrace (C.pMap θ η H G)) ∧ Continuous (C.projectedTrace (C.qMap K)) ∧
    Continuous (C.higgsCorrection K θ η H G) := by
  refine ⟨C.continuous_projectedTrace u cm r s res res' (C.tests_p u r s res res') ?_,
    C.continuous_projectedTrace u cm r s res res' (C.tests_q u r s res') ?_,
    (C.continuous_projectedTrace u cm r s res res' (C.tests_t u r s res res') ?_).sub
      (C.continuous_projectedTrace u cm r s res res' (C.tests_b u r s res res') ?_)⟩
  all_goals intros; simp [pMap_rotate, qMap_rotate, tMap_rotate, bMap_rotate, norm_smul]

variable [FiniteDimensional ℝ B] [MeasurableSpace (B × V)] [BorelSpace (B × V)]
    [MeasurableSpace X] [BorelSpace X]

/-- Definitions 5.22 and 6.9. The final subtraction is the pullback
of the sum of the two corrections on the base. -/
def wedgeDegree (K : TotalJ Q) (θ : HiggsTensor P) (η : HiggsTensor Q)
    (H : Horizontal P) (G : Horizontal Q)
    (A : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)
    (D : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ)
    (ζ₁ ζ₂ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ) : ℝ :=
  C.wedgeIntegral u cm (graphPull F A D) -
  C.wedgeIntegral u cm (C.partialForm θ η H G) +
  C.wedgeIntegral u cm (C.dbarForm K) +
  (∫ x, C.higgsCorrection K θ η H G x
    ∂(realSourceMetric g.source cm).volume (Module.finBasis ℝ (B × V)) n) / n -
  C.wedgeIntegral u cm (basePull P ζ₁ ζ₂)

variable [CompactSpace X]

include r s res res' in
/-- Equality with the four trace integrals. The basic term is compared
pointwise, so the comparison holds for any pair of base forms. -/
theorem pullbackDegree_eq_wedgeDegree (ha : ∀ x, (A x).IsAlt) (hd : ∀ z, (D z).IsAlt)
    (hn : 0 < n) (ζ₁ ζ₂ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ) :
    C.pullbackDegree K θ η H G A D ζ₁ ζ₂
      ((realSourceMetric g.source cm).volume (Module.finBasis ℝ (B × V)) n) =
      C.wedgeDegree u cm K θ η H G A D ζ₁ ζ₂ := by
  let μ := (realSourceMetric g.source cm).volume (Module.finBasis ℝ (B × V)) n
  let _ : IsLocallyFiniteMeasure μ := (realSourceMetric g.source cm).locallyFinite _ _
  have hi : ∀ {f : X → ℝ}, Continuous f → Integrable f μ :=
    fun {_} a => a.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₁ := hi (C.continuous_firstTrace u cm r ha)
  have h₂ := hi (C.continuous_secondTrace u cm r s hd)
  have hp : C.wedgeIntegral u cm (graphPull F A D) =
      ((∫ x, C.firstTrace A x ∂μ) + (∫ x, C.secondTrace D x ∂μ)) / n := by
    rw [C.wedgeIntegral_eq u cm hn, integral_div, ← integral_add h₁ h₂]
    refine congrArg (· / (n : ℝ)) (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    simp only [firstTrace, secondTrace, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have eg (v : RealT B V x) : graphVector F x v = (v, F.d x v) := F.d_graph x v
    rw [graphPull, eg, eg]
    rfl
  obtain ⟨hp',hq',ht'⟩ := C.projected_continuity u cm r s res res'
  have it := hi ht'
  have ip := hi hp'
  have iq := hi hq'
  have hc : (∫ x, C.tangentialTrace K θ η H G x ∂μ) =
      -(∫ x, C.projectedTrace (C.pMap θ η H G) x ∂μ) +
        (∫ x, C.projectedTrace (C.qMap K) x ∂μ) + (∫ x, C.higgsCorrection K θ η H G x ∂μ) := by
    simp only [tangentialTrace_split]
    have im : Integrable (fun x => -C.projectedTrace (C.pMap θ η H G) x) μ := ip.neg
    have isum : Integrable (fun x => -C.projectedTrace (C.pMap θ η H G) x +
        C.projectedTrace (C.qMap K) x) μ := im.add iq
    rw [integral_add isum it, integral_add im iq, integral_neg]
  rw [pullbackDegree, wedgeDegree, hp, C.wedgeIntegral_eq u cm hn,
    C.wedgeIntegral_eq u cm hn, C.wedgeIntegral_eq u cm hn]
  simp only [partialForm_diag, dbarForm_diag, integral_div]
  rw [hc]
  change _ = _ - (∫ x, C.projectedTrace (C.pMap θ η H G) x ∂μ) / n +
    (∫ x, C.projectedTrace (C.qMap K) x ∂μ) / n + _ - (∫ x, C.basicTrace ζ₁ ζ₂ x ∂μ) / n
  ring

include r s res res' in
/-- The exterior formula is independent of both the unitary frame and the
isometric realization of the vertical product. -/
theorem wedgeDegree_independent {E' : X → Type*}
    [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℂ (E' x)]
    (C' : GraphChart F I E' n) [∀ x, (C'.tangent x).HasOrthogonalProjection]
    (u' : C'.IsUnitaryFor g) (ha : ∀ x, (A x).IsAlt) (hd : ∀ z, (D z).IsAlt)
    (hn : 0 < n) (ζ₁ ζ₂ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ)
    (hz : ∀ y, (ζ₁ y + ζ₂ y).IsAlt) :
    C.wedgeDegree u cm K θ η H G A D ζ₁ ζ₂ = C'.wedgeDegree u' cm K θ η H G A D ζ₁ ζ₂ := by
  rw [← C.pullbackDegree_eq_wedgeDegree u cm r s res res' ha hd hn,
    ← C'.pullbackDegree_eq_wedgeDegree u' cm r s res res' ha hd hn]
  exact C.pullbackDegree_independent C' u u' K θ η H G A D ζ₁ ζ₂ _ ha hd hz

end GraphChart

namespace SmoothMorphism

variable (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic)
    (H : RealConnection B V P.f) (G : RealConnection B W Q.f)
    (g₁ : FiberwiseKahlerMetric P) (g₂ : FiberwiseKahlerMetric Q)
    (h : (x : X) → Hermitian _ ((inducedJ P H).J x))
    (cont : ContinuousForm (B × V) (fun x => (h x).fundamentalForm))
    (θ : AlmostHiggsField P) (η : AlmostHiggsField Q)
    (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (ηbar : (z : Z) → antiSpace B →ₗ[ℂ] Q.T10 z)
    (hs : SmoothConjugateField P θbar) (ht : SmoothConjugateField Q ηbar)
    [FiniteDimensional ℝ B] [MeasurableSpace (B × V)] [BorelSpace (B × V)]
    [MeasurableSpace X] [BorelSpace X]

local notation "mGraph" => bundleMetric H g₁ g₂ h
local notation "I₂" => inducedJ Q G
local notation "T₁" => realHiggs P θ
local notation "T₂" => realHiggs Q η
local notation "D₁" => shiftedHorizontal P H θ θbar hs
local notation "D₂" => shiftedHorizontal Q G η ηbar ht

/-- The source measure in the metric degree is exactly the absolute
top form of the unitary graph chart, in every real reference basis. -/
theorem sourceVolume_spec (b : Module.Basis (Fin (2 * sourceDim B V)) ℝ (B × V))
    (p : X) (A : Set X) (ha : MeasurableSet A) (hp : A ⊆ (chartAt (B × V) p).source) :
    sourceVolume H h cont A = ∫⁻ z in (chartAt (B × V) p) '' A,
      ENNReal.ofReal |Bochner.wedgeEval
        (GraphChart.sourceVectors b p ((chartAt (B × V) p).symm z))
        ((F.unitaryChart mGraph hf).sourceTop mGraph ((chartAt (B × V) p).symm z))| ∂b.addHaar :=
  ((F.unitaryChart mGraph hf).sourceVolume_iff (F.unitaryChart_isUnitaryFor mGraph hf)
    (continuous_sourceMetric H h cont) b (sourceVolume H h cont)).mp rfl p A ha hp

variable [CompactSpace X]
    {A : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ}
    {D : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ}

/-- The metric degree in the orthogonally projected graph model is
the combined degree of Definition 5.22, with the correction of Definition 6.9.
All terms use the source top power. -/
theorem metricDegree_eq_wedgeDegree
    (i₁ : Bochner.Induces g₁ H A) (i₂ : Bochner.Induces g₂ G D)
    (c₁ : ContinuousForm (B × V) A) (c₂ : ContinuousForm (B × W) D)
    (hn : 0 < sourceDim B V) (ζ₁ ζ₂ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ) :
    F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf A D ζ₁ ζ₂ (sourceVolume H h cont) =
      (F.unitaryChart mGraph hf).wedgeDegree (F.unitaryChart_isUnitaryFor mGraph hf)
        (continuous_sourceMetric H h cont) I₂ T₁ T₂ D₁ D₂ A D ζ₁ ζ₂ :=
  (F.unitaryChart mGraph hf).pullbackDegree_eq_wedgeDegree
    (F.unitaryChart_isUnitaryFor mGraph hf) (continuous_sourceMetric H h cont)
    (bundle_continuousData P H θ θbar hs c₁) (bundle_continuousData Q G η ηbar ht c₂)
    (fun x a b => (i₁.restricts x a b).trans (fiberHermitian_im P g₁ x a b).symm)
    (fun z a b => (i₂.restricts z a b).trans (fiberHermitian_im Q g₂ z a b).symm)
    i₁.alternating i₂.alternating hn ζ₁ ζ₂

end SmoothMorphism

end
end NonlinearBKNMorphism.Graphs
