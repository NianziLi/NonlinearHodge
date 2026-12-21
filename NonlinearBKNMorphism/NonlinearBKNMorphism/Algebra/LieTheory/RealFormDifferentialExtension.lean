import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Abel

namespace NzLean.Algebra.RealFormDifferentialExtension

noncomputable section

open Filter ChartedSpace IsManifold
open scoped Manifold ContDiff Topology

/-
Li–Sheng, arXiv:2602.13838v3, Associated bundles, Definition 2.34,
line 1051. This is the differential extension step of `CentralQuotientHolomorphicExtension` used in `ReductiveComplexGroup`.

We represent tangent spaces at the identity in the identity charts.
We use the standard definition [X,Y] = (d Ad at 1)(X)(Y), where Ad(g)
is the differential at 1 of conjugation by g. Lie homomorphisms are
written out as linear maps satisfying the bracket equation.
-/

def conjugateBy {G : Type*} [Group G] (g h : G) : G := g * h * g⁻¹

private lemma conjugateBy_one {G : Type*} [Group G] (g : G) :
    conjugateBy g 1 = 1 := by
  simp [conjugateBy]

def coordMap (E F : Type*) [TopologicalSpace E] [TopologicalSpace F]
    {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [ChartedSpace E G] [ChartedSpace F H] (f : G → H) (z : E) : F :=
  chartAt F (1 : H) (f ((chartAt E (1 : G)).symm z))

section IdentityChart

variable (E : Type*) [TopologicalSpace E]
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]

def unitCoord : E := chartAt E (1 : G) (1 : G)

private lemma inverse_unit :
    (chartAt E (1 : G)).symm (unitCoord E G) = 1 :=
  (chartAt E (1 : G)).left_inv (mem_chart_source E (1 : G))

def conjugationCoord (x : E) : E → E :=
  coordMap E E (conjugateBy ((chartAt E (1 : G)).symm x))

end IdentityChart

section ChartMaps

variable (E F : Type*) [TopologicalSpace E] [TopologicalSpace F]
  {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [ChartedSpace E G] [ChartedSpace F H]

private lemma coord_unit (f : G → H) (h : f 1 = 1) :
    coordMap E F f (unitCoord E G) = unitCoord F H := by
  change chartAt F (1 : H) (f ((chartAt E (1 : G)).symm (unitCoord E G))) =
    chartAt F (1 : H) (1 : H)
  rw [inverse_unit, h]

private lemma cancel_chart (f : G → H) (hf : Continuous f) (h : f 1 = 1) :
    ∀ᶠ z in 𝓝 (unitCoord E G),
      (chartAt F (1 : H)).symm (coordMap E F f z) =
        f ((chartAt E (1 : G)).symm z) := by
  have hc : ContinuousAt (chartAt E (1 : G)).symm (unitCoord E G) :=
    (chartAt E (1 : G)).symm.continuousAt
      ((chartAt E (1 : G)).map_source (mem_chart_source E (1 : G)))
  have hd : ContinuousAt f ((chartAt E (1 : G)).symm (unitCoord E G)) :=
    hf.continuousAt
  have hm : ∀ᶠ t in 𝓝 (f ((chartAt E (1 : G)).symm (unitCoord E G))),
      t ∈ (chartAt F (1 : H)).source := by
    rw [inverse_unit, h]
    exact (chartAt F (1 : H)).open_source.mem_nhds (mem_chart_source F (1 : H))
  have he := Filter.Tendsto.eventually hc (Filter.Tendsto.eventually hd hm)
  exact he.mono fun _ hz => (chartAt F (1 : H)).left_inv hz

/- The homomorphism identity for conjugation holds in the two charts
as germs. Both chart cancellations are justified on neighborhoods. -/
private lemma coordinate_conjugation (f : G →* H) (hf : Continuous f)
    (hc : ∀ g : G, Continuous (conjugateBy g)) :
    ∀ᶠ x in 𝓝 (unitCoord E G),
      (coordMap E F f ∘ conjugationCoord E G x) =ᶠ[𝓝 (unitCoord E G)]
        (conjugationCoord F H (coordMap E F f x) ∘ coordMap E F f) := by
  have hd := cancel_chart E F f hf (map_one f)
  refine hd.mono ?_
  intro x hx
  let g := (chartAt E (1 : G)).symm x
  have hk := cancel_chart E E (conjugateBy g) (hc g) (conjugateBy_one g)
  refine (hd.and hk).mono ?_
  intro y hy
  change chartAt F (1 : H) (f ((chartAt E (1 : G)).symm
      (coordMap E E (conjugateBy g) y))) =
    chartAt F (1 : H) (conjugateBy
      ((chartAt F (1 : H)).symm (coordMap E F f x))
      ((chartAt F (1 : H)).symm (coordMap E F f y)))
  rw [hy.2, hx, hy.1]
  simp only [g, conjugateBy, map_mul, map_inv]

end ChartMaps

private lemma smooth_coords (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (E F : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [ChartedSpace E G] [ChartedSpace F H] (f : G → H)
    (hf : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, F) ∞ f) (hone : f 1 = 1) :
    ContDiffAt 𝕜 ∞ (coordMap E F f) (unitCoord E G) := by
  have h := hf (1 : G)
  rw [contMDiffAt_iff] at h
  have d := h.2.contDiffAt (by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _
    exact ⟨z, rfl⟩)
  change ContDiffAt 𝕜 ∞
    (fun z : E => chartAt F (f 1) (f ((chartAt E (1 : G)).symm z)))
    (unitCoord E G) at d
  rw [hone] at d
  exact d

section Bracket

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]

/-- The adjoint action in identity-chart coordinates. -/
def adjointCoord (x : E) : E →L[𝕜] E :=
  fderiv 𝕜 (conjugationCoord E G x) (unitCoord E G)

/-- The Lie bracket obtained by differentiating the adjoint action. -/
def tangentBracket : E →L[𝕜] (E →L[𝕜] E) :=
  fderiv 𝕜 (adjointCoord 𝕜 E G) (unitCoord E G)

variable [LieGroup 𝓘(𝕜, E) ∞ G]

private lemma smooth_conjugate (g : G) :
    ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ (conjugateBy g) := by
  have a : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ (fun _ : G => g) := by
    apply contMDiff_const
  have b : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ (fun y : G => y) := contMDiff_id
  exact (a.mul b).mul a.inv

private lemma conjugate_derivative (x : E) :
    HasFDerivAt (conjugationCoord E G x) (adjointCoord 𝕜 E G x)
      (unitCoord E G) := by
  let g := (chartAt E (1 : G)).symm x
  have h := smooth_coords 𝕜 E E (conjugateBy g)
    (smooth_conjugate 𝕜 E G g) (conjugateBy_one g)
  exact (h.differentiableAt (by decide)).hasFDerivAt

private lemma joint_conjugation :
    ContDiffAt 𝕜 ∞ (Function.uncurry (conjugationCoord E G))
      (unitCoord E G, unitCoord E G) := by
  have a : ContMDiff ((𝓘(𝕜, E)).prod (𝓘(𝕜, E))) 𝓘(𝕜, E) ∞
      (fun p : G × G => p.1) := contMDiff_fst
  have b : ContMDiff ((𝓘(𝕜, E)).prod (𝓘(𝕜, E))) 𝓘(𝕜, E) ∞
      (fun p : G × G => p.2) := contMDiff_snd
  have h : ContMDiff ((𝓘(𝕜, E)).prod (𝓘(𝕜, E))) 𝓘(𝕜, E) ∞
      (fun p : G × G => conjugateBy p.1 p.2) := (a.mul b).mul a.inv
  have h0 := h ((1 : G), (1 : G))
  rw [contMDiffAt_iff] at h0
  have d := h0.2.contDiffAt (by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _
    exact ⟨⟨z.1, z.2⟩, rfl⟩)
  change ContDiffAt 𝕜 ∞
    (fun z : E × E => chartAt E (conjugateBy (1 : G) 1)
      (conjugateBy ((chartAt E (1 : G)).symm z.1)
        ((chartAt E (1 : G)).symm z.2)))
    (unitCoord E G, unitCoord E G) at d
  rw [conjugateBy_one] at d
  exact d

private lemma adjoint_derivative (y : E) :
    HasFDerivAt (fun x => adjointCoord 𝕜 E G x y)
      ((ContinuousLinearMap.apply 𝕜 E y).comp (tangentBracket 𝕜 E G))
      (unitCoord E G) := by
  have hd : ContDiffAt 𝕜 1 (adjointCoord 𝕜 E G) (unitCoord E G) := by
    unfold adjointCoord
    refine ContDiffAt.fderiv (f := conjugationCoord E G)
      (g := fun _ : E => unitCoord E G) (joint_conjugation 𝕜 E G) ?_ ?_
    · apply contDiffAt_const
    · decide
  have ha : HasFDerivAt (adjointCoord 𝕜 E G) (tangentBracket 𝕜 E G)
      (unitCoord E G) :=
    (hd.differentiableAt (by decide)).hasFDerivAt
  exact (ContinuousLinearMap.apply 𝕜 E y).hasFDerivAt.comp (unitCoord E G) ha

end Bracket

/-- The real differential at the identity, expressed in the identity charts. -/
def differential (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [ChartedSpace E G] [ChartedSpace F H] (f : G →* H) : E →L[ℝ] F :=
  fderiv ℝ (coordMap E F f) (unitCoord E G)

/- Differentiate a commuting diagram, restricting the complex derivative
on the target to real scalars. -/
private lemma differentiate_square
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F]
    {f g : E → F} {a : E → E} {b : F → F} {u : E}
    {S T : E →L[ℝ] F} {A : E →L[ℝ] E} {B : F →L[ℂ] F}
    (hf : HasFDerivAt f T u) (ha : HasFDerivAt a A u)
    (hg : HasFDerivAt g S (a u)) (hb : HasFDerivAt b B (f u))
    (he : (g ∘ a) =ᶠ[𝓝 u] (b ∘ f)) (x : E) :
    S (A x) = B (T x) := by
  have hl : HasFDerivAt (b ∘ f) (S.comp A) u :=
    (hg.comp u ha).congr_of_eventuallyEq he.symm
  have hr := (hb.restrictScalars ℝ).comp u hf
  exact congrArg (fun D : E →L[ℝ] F => D x) (hl.unique hr)

/- Differentiating conjugation first in its second argument gives
intertwining of Ad. Differentiating again gives preservation of brackets. -/
private lemma differential_bracket (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F]
    {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [ChartedSpace E G] [ChartedSpace F H]
    [LieGroup 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℂ, F) ∞ H]
    (f : G →* H) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (x y : E) :
    differential E F f (tangentBracket ℝ E G x y) =
      tangentBracket ℂ F H (differential E F f x) (differential E F f y) := by
  let u := unitCoord E G
  let φ := coordMap E F f
  let T := differential E F f
  have h0 : φ u = unitCoord F H := coord_unit E F f (map_one f)
  have hd : HasFDerivAt φ T u :=
    ((smooth_coords ℝ E F f hf (map_one f)).differentiableAt (by decide)).hasFDerivAt
  have he := coordinate_conjugation E F f hf.continuous
    (fun g => (smooth_conjugate ℝ E G g).continuous)
  have step : (fun z => T (adjointCoord ℝ E G z y)) =ᶠ[𝓝 u]
      (fun z => adjointCoord ℂ F H (φ z) (T y)) := by
    refine he.mono ?_
    intro z hz
    let g := (chartAt E (1 : G)).symm z
    have hu : conjugationCoord E G z u = u :=
      coord_unit E E (conjugateBy g) (conjugateBy_one g)
    have hd' : HasFDerivAt φ T (conjugationCoord E G z u) := by
      rw [hu]
      exact hd
    have hb := conjugate_derivative ℂ F H (φ z)
    rw [← h0] at hb
    exact differentiate_square hd (conjugate_derivative ℝ E G z) hd' hb hz y
  have hb := adjoint_derivative ℂ F H (T y)
  rw [← h0] at hb
  exact differentiate_square hd (adjoint_derivative ℝ E G y)
    T.hasFDerivAt hb step x

section Scalars

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

private lemma cast_action (r : ℝ) (v : V) : (r : ℂ) • v = r • v :=
  IsScalarTower.algebraMap_smul ℂ r v

private lemma commute_I (r : ℝ) (v : V) :
    r • (Complex.I • v) = Complex.I • (r • v) := by
  rw [← cast_action r (Complex.I • v), ← cast_action r v,
    ← mul_smul, ← mul_smul, mul_comm]

private lemma split_scalar (c : ℂ) (v : V) :
    c • v = c.re • v + c.im • (Complex.I • v) := by
  calc
    c • v = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • v :=
      congrArg (fun a : ℂ => a • v) (Complex.re_add_im c).symm
    _ = _ := by rw [add_smul, mul_smul, cast_action, cast_action]

end Scalars

section ComplexPairs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private lemma rotate_pair (x y : V) :
    Complex.I • (x + Complex.I • y) = -y + Complex.I • x := by
  rw [smul_add, ← mul_smul, Complex.I_mul_I, neg_one_smul, add_comm]

private lemma bracket_pair (b : V →L[ℂ] (V →L[ℂ] V)) (x y s t : V) :
    b (x + Complex.I • y) (s + Complex.I • t) =
      (b x s - b y t) + Complex.I • (b x t + b y s) := by
  simp only [map_add, map_smul, add_apply, smul_apply, smul_add]
  rw [← mul_smul, Complex.I_mul_I, neg_one_smul]
  abel

end ComplexPairs

/- The direct sum gives unique real coordinates. Multiplication by i
rotates these coordinates from (x,y) to (-y,x). -/
private lemma extend_pair {X E F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F]
    (bL : X →L[ℝ] (X →L[ℝ] X))
    (bP : E →L[ℂ] (E →L[ℂ] E)) (bH : F →L[ℂ] (F →L[ℂ] F))
    (j : X →L[ℝ] E) (d : X →L[ℝ] F)
    (hsum : Function.Bijective (fun z : X × X => j z.1 + Complex.I • j z.2))
    (hj : ∀ x y, j (bL x y) = bP (j x) (j y))
    (hd : ∀ x y, d (bL x y) = bH (d x) (d y)) :
    (∃! A : E →ₗ[ℂ] F,
      (∀ x y : E, A (bP x y) = bH (A x) (A y)) ∧
      (∀ x : X, A (j x) = d x)) ∧
    (∀ A : E →ₗ[ℂ] F, (∀ x : X, A (j x) = d x) →
      ∀ x y : X, A (j x + Complex.I • j y) = d x + Complex.I • d y) := by
  let encode : X × X → E := fun z => j z.1 + Complex.I • j z.2
  have bij : Function.Bijective encode := hsum
  let decode : E → X × X := fun z => Classical.choose (bij.2 z)
  have inverse (p : X × X) : decode (encode p) = p := by
    apply bij.1
    exact Classical.choose_spec (bij.2 (encode p))
  let value : X × X → F := fun z => d z.1 + Complex.I • d z.2
  let a : E → F := fun z => value (decode z)
  have hp (x y : X) : a (j x + Complex.I • j y) = d x + Complex.I • d y :=
    congrArg value (inverse (x, y))
  have parts (z : E) : ∃ x y : X, j x + Complex.I • j y = z := by
    obtain ⟨p, h⟩ := bij.2 z
    exact ⟨p.1, p.2, h⟩
  have addA (z w : E) : a (z + w) = a z + a w := by
    obtain ⟨x, y, rfl⟩ := parts z
    obtain ⟨s, t, rfl⟩ := parts w
    have e : j x + Complex.I • j y + (j s + Complex.I • j t) =
        j (x + s) + Complex.I • j (y + t) := by
      simp only [map_add, smul_add]
      exact add_add_add_comm _ _ _ _
    rw [e, hp (x + s) (y + t), hp x y, hp s t]
    simp only [map_add, smul_add]
    exact add_add_add_comm _ _ _ _
  have realA (r : ℝ) (z : E) : a (r • z) = r • a z := by
    obtain ⟨x, y, rfl⟩ := parts z
    have e : r • (j x + Complex.I • j y) =
        j (r • x) + Complex.I • j (r • y) := by
      rw [smul_add, map_smul, map_smul, commute_I]
    rw [e, hp (r • x) (r • y), hp x y, map_smul, map_smul,
      smul_add, commute_I]
  have imagA (z : E) : a (Complex.I • z) = Complex.I • a z := by
    obtain ⟨x, y, rfl⟩ := parts z
    rw [hp x y, rotate_pair, ← map_neg j y, hp (-y) x, rotate_pair, map_neg]
  have complexA (c : ℂ) (z : E) : a (c • z) = c • a z := by
    rw [split_scalar c z, addA, realA, realA, imagA, split_scalar c (a z)]
  let A : E →ₗ[ℂ] F :=
    { toFun := a
      map_add' := addA
      map_smul' := complexA }
  have hr (x : X) : A (j x) = d x := by
    change a (j x) = d x
    simpa only [map_zero, smul_zero, add_zero] using hp x 0
  have transfer (x y : X) : A (bP (j x) (j y)) = bH (d x) (d y) := by
    rw [← hj x y, hr, hd]
  have forced (B : E →ₗ[ℂ] F) (hB : ∀ x : X, B (j x) = d x) (x y : X) :
      B (j x + Complex.I • j y) = d x + Complex.I • d y := by
    rw [map_add, map_smul, hB x, hB y]
  refine ⟨⟨A, ⟨?_, hr⟩, ?_⟩, forced⟩
  · intro z w
    obtain ⟨x, y, rfl⟩ := parts z
    obtain ⟨s, t, rfl⟩ := parts w
    rw [bracket_pair bP, forced A hr x y, forced A hr s t, bracket_pair bH]
    simp only [map_add, map_sub, map_smul, transfer]
  · intro B hB
    apply LinearMap.ext
    intro z
    obtain ⟨x, y, rfl⟩ := parts z
    exact (forced B hB.2 x y).trans (forced A hr x y).symm

private lemma realTower (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
    IsScalarTower ℝ ℂ V := by
  let _ : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  change IsScalarTower ℝ ℂ V
  constructor
  intro r c v
  change (r • c) • v = (algebraMap ℝ ℂ r) • (c • v)
  rw [Algebra.smul_def r c, mul_smul]

/-- The differential of a smooth homomorphism on a compact connected
real form extends uniquely to a complex Lie algebra homomorphism.
The map j is the actual differential of the subgroup inclusion.
Bijectivity of the displayed sum map expresses the real direct sum,
including the identification of Lie(L) with its image. The final
conjunct gives the formula for every complex-linear extension. -/
theorem extendDifferential
    {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {P H : Type*} [Group P] [Group H] [TopologicalSpace P] [TopologicalSpace H]
    [ChartedSpace E P] [ChartedSpace F H]
    [LieGroup 𝓘(ℂ, E) ∞ P] [LieGroup 𝓘(ℂ, F) ∞ H]
    (L : Subgroup P) [CompactSpace L] [ConnectedSpace L]
    [ChartedSpace X L] [LieGroup 𝓘(ℝ, X) ∞ L]
    (_hcomponent : (L : Set P) ⊆ connectedComponent (1 : P)) :
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
    letI : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
    let j := differential X E L.subtype
    ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ L.subtype →
    Function.Bijective (fun z : X × X => j z.1 + Complex.I • j z.2) →
    ∀ f : L →* H, ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, F) ∞ f →
      let d := differential X F f
      (∃! A : E →ₗ[ℂ] F,
        (∀ x y : E, A (tangentBracket ℂ E P x y) =
          tangentBracket ℂ F H (A x) (A y)) ∧
        (∀ x : X, A (j x) = d x)) ∧
      (∀ A : E →ₗ[ℂ] F, (∀ x : X, A (j x) = d x) →
        ∀ x y : X, A (j x + Complex.I • j y) = d x + Complex.I • d y) := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  let _ : IsScalarTower ℝ ℂ E := realTower E
  let _ : IsScalarTower ℝ ℂ F := realTower F
  exact fun hi hsum f hf =>
    extend_pair (tangentBracket ℝ X L) (tangentBracket ℂ E P)
      (tangentBracket ℂ F H) (differential X E L.subtype)
      (differential X F f) hsum
      (differential_bracket X E L.subtype hi) (differential_bracket X F f hf)

end

end NzLean.Algebra.RealFormDifferentialExtension
