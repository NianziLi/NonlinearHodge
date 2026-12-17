import ComplexFiberBundle.Geometry.ChernConnections.DescendedCurvatureFormula
import ComplexFiberBundle.Geometry.KahlerFibrations.FiberwiseKahlerReduction

/-!
Li–Sheng, Associated relatively Kähler bundles, proof of Proposition 4.24,
source line 1767, and Lemma 4.21.

The reduced principal bundle is the subtype R of the original principal
bundle. The form θ is the unique descendant constructed by `DescendedCurvatureFormula`. We compute
its evaluation on the product tangent representatives of fiber vectors and
use the uniqueness assertion of `FiberwiseKahlerReduction` on the associated vertical-pair quotient.
-/

noncomputable section

open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry (ComplexManifold)
open NonlinearHodge.PaperGeometry.RelativeSymplectic (Form)

namespace NzLean.RelativelyKahlerFibrations.CouplingInReductionFrames

open Lemma426 (PrincipalAtlas PrincipalConnection SmoothClosed tangentD)
open Atlas420 (Directions Principal ByAutomorphisms Kahler VerticalPairs pull)
open KahlerReduction421 (Reduction isometries induced fiberwiseKahlerReduction)
open DescendedCurvatureFormula (descended_curvature_formula)

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

/-- The restriction of the given G-action to the compact subgroup. -/
def actionOnY {G : Type} [Group G] (Y : ComplexManifold.{0})
    [MulAction G Y.carrier] (K : Subgroup G) (k : ↥K) (y : Y.carrier) :
    Y.carrier := (k : G) • y

/-- Read the two tangent vectors at their common point in the model space. -/
def onDirections (Y : ComplexManifold.{0})
    (F : Y.carrier → Y.model → Y.model → ℝ) (t : Directions Y) : ℝ := by
  rcases t with ⟨y,u,v⟩
  exact F y u v

/-- The real two-form on Y in the tangent-pair convention of Lemma 4.21. -/
def modelEvaluation (Y : ComplexManifold.{0}) [NormedSpace ℝ Y.model]
    (ωY : Y.carrier → Form Y.model) : Directions Y → ℝ :=
  onDirections Y (fun y u v => ωY y u v)

/-- In the product tangent model the inclusion iₚ sends u to (0,u).
Evaluation of q*θ on these representatives is the fiber pullback in frame p,
where the fiber identification is y ↦ q(p,y). -/
def framePull (T W : Type)
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {M X : Type} [TopologicalSpace M] [ChartedSpace T M]
    [TopologicalSpace X] [ChartedSpace W X]
    (Y : ComplexManifold.{0}) [NormedSpace ℝ Y.model]
    (q : M × Y.carrier → X) (θ : X → Form W) (p : M) :
    Directions Y → ℝ :=
  letI : ChartedSpace (T × Y.model) (M × Y.carrier) :=
    prodChartedSpace T M Y.model Y.carrier
  onDirections Y (fun y u v =>
    θ (q (p,y))
      (tangentD ℝ (T × Y.model) W q (p,y) (0,u))
      (tangentD ℝ (T × Y.model) W q (p,y) (0,v)))

private theorem tangentZero {D E M N : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace D M]
    [TopologicalSpace N] [ChartedSpace E N]
    (f : M → N) (x : M) :
    tangentD ℝ D E f x (0 : D) = (0 : E) := by
  first
  | exact map_zero _
  | unfold tangentD
    exact map_zero _

/-- After the connection component vanishes, the curvature correction in
`DescendedCurvatureFormula` is independent of the two fiber vectors. Bilinearity at the zero pair
forces that correction to vanish. -/
private theorem removeCorrection {V W : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (θ : Form W) (ωY : Form V) (D : V → W) (d0 : D 0 = 0)
    {a : V} {c : ℝ}
    (h : ∀ u v : V, θ (D u) (D v) = ωY (u - a) (v - a) - c)
    (ha : a = 0) (u v : V) : θ (D u) (D v) = ωY u v := by
  have h00 := (h 0 0).symm
  simp only [ha, sub_zero, d0, map_zero] at h00
  rw [zero_sub, neg_eq_zero] at h00
  simpa only [ha, h00, sub_zero] using h u v

/-- Proposition 4.24, fiber restriction step.

A is the connection A_K on the reduction. The compatibility equations
identify its principal atlas with the restriction of the original action.
The Kähler and invariance hypotheses are expressed on the same form ωY in
the real differential convention of `DescendedCurvatureFormula` and the tangent-pair convention
of `FiberwiseKahlerReduction`. The last equivalence characterizes the vertical restriction of θ
on all associated vertical tangent pairs, including its existence and
uniqueness as the reduction metric η. -/
theorem coupling_in_reduction_frames
    {D E U L T W G S P X : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [Group G] [TopologicalSpace G] [ChartedSpace D G]
    [TopologicalSpace S] [ChartedSpace E S]
    [TopologicalSpace P] [ChartedSpace U P]
    [TopologicalSpace X] [ChartedSpace W X]
    [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [FiniteDimensional ℝ U]
    [T2Space G] [SecondCountableTopology G]
    [LieGroup 𝓘(ℝ,D) ∞ G]
    [IsManifold 𝓘(ℝ,E) ∞ S]
    [IsManifold 𝓘(ℝ,U) ∞ P]
    [IsManifold 𝓘(ℝ,W) ∞ X]
    (B : Principal D E U G S P)
    (Y : ComplexManifold.{0}) [MulAction G Y.carrier]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier]
    [IsManifold 𝓘(ℂ,Y.model) ∞ Y.carrier]
    (a : ByAutomorphisms D G Y)
    (ωY : Y.carrier → Form Y.model)
    (hY : Kahler Y (modelEvaluation Y ωY))
    (K : Subgroup G) (hK : IsCompact (K : Set G))
    (pres : K ≤ isometries Y a (modelEvaluation Y ωY))
    (R : Set P) (r : Reduction B K R)
    [ChartedSpace L ↥K] [ChartedSpace T ↥R]
    [LieGroup 𝓘(ℝ,L) ∞ ↥K]
    [IsManifold 𝓘(ℝ,T) ∞ ↥R]
    (π : PrincipalAtlas ℝ E L T S ↥K ↥R)
    (compat : ∀ p : ↥R, π.proj p = B.base p.val ∧
      ∀ k : ↥K, (π.act (p,k)).val = B.right p.val k.val)
    (A : PrincipalConnection π)
    (actSmooth : ContMDiff ((𝓘(ℝ,Y.model)).prod (𝓘(ℝ,L)))
      𝓘(ℝ,Y.model) ∞
      (fun z : Y.carrier × ↥K => actionOnY Y K (z.2⁻¹) z.1))
    (actHol : ∀ k : ↥K, MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model)
      (actionOnY Y K k))
    (hω : SmoothClosed ωY)
    (type11 : ∀ (y : Y.carrier) (u v : Y.model),
      ωY y (Complex.I • u) (Complex.I • v) = ωY y u v)
    (positive : ∀ (y : Y.carrier) (u : Y.model),
      u ≠ 0 → 0 < ωY y u (Complex.I • u))
    (preserves : ∀ (k : ↥K) (y : Y.carrier) (u v : Y.model),
      ωY (actionOnY Y K k y)
        (tangentD ℝ Y.model Y.model (actionOnY Y K k) y u)
        (tangentD ℝ Y.model Y.model (actionOnY Y K k) y v) = ωY y u v)
    (μ : Y.carrier → L →L[ℝ] ℝ)
    (hμ : ContMDiff 𝓘(ℝ,Y.model) 𝓘(ℝ,L →L[ℝ] ℝ) ∞ μ)
    (equivariant : ∀ (k : ↥K) (y : Y.carrier) (ξ : L),
      μ (actionOnY Y K (k⁻¹) y)
        (tangentD ℝ L L (fun h : ↥K => k⁻¹ * h * k) 1 ξ) = μ y ξ)
    (moment : ∀ (y : Y.carrier) (ξ : L) (v : Y.model),
      tangentD ℝ Y.model ℝ (fun z => μ z ξ) y v =
        -(ωY y (tangentD ℝ L Y.model
          (fun k : ↥K => actionOnY Y K (k⁻¹) y) 1 ξ) v)) :
    letI : ChartedSpace (T × Y.model) (↥R × Y.carrier) :=
      prodChartedSpace T ↥R Y.model Y.carrier
    ∀ (q : PrincipalAtlas ℝ W L (T × Y.model) X ↥K (↥R × Y.carrier))
      (diagonal : ∀ (z : ↥R × Y.carrier) (k : ↥K),
        q.act (z,k) = (π.act (z.1,k), actionOnY Y K (k⁻¹) z.2)),
      let θ : X → Form W := Classical.choose
        (descended_curvature_formula (V := Y.model) (W := W) (X := X)
          A (actionOnY Y K)
          (fun y => one_smul G y)
          (fun k l y => mul_smul (k : G) (l : G) y)
          actSmooth actHol ωY hω type11 positive preserves
          μ hμ equivariant moment q diagonal)
      let η := induced B Y a (modelEvaluation Y ωY) pres r
      (∀ (s : S) (p : ↥R), π.proj p = s →
        framePull T W Y q.proj θ p = modelEvaluation Y ωY ∧
        modelEvaluation Y ωY = pull B Y η p.val) ∧
      (∀ w : VerticalPairs B Y → ℝ,
        (∀ (s : S) (p : ↥R), π.proj p = s →
          pull B Y w p.val = framePull T W Y q.proj θ p) ↔ w = η) := by
  letI : ChartedSpace (T × Y.model) (↥R × Y.carrier) :=
    prodChartedSpace T ↥R Y.model Y.carrier
  refine fun q diagonal => ?_
  have desc := descended_curvature_formula (V := Y.model) (W := W) (X := X)
    A (actionOnY Y K)
    (fun y => one_smul G y)
    (fun k l y => mul_smul (k : G) (l : G) y)
    actSmooth actHol ωY hω type11 positive preserves
    μ hμ equivariant moment q diagonal
  let θ : X → Form W := Classical.choose desc
  -- `DescendedCurvatureFormula` computes the defining pullback, including the exterior derivative
  -- of the moment-map pairing, on arbitrary product tangent vectors.
  have formula := (Classical.choose_spec desc).2.2.2
  have hframe (p : ↥R) :
      framePull T W Y q.proj θ p = modelEvaluation Y ωY := by
    unfold framePull modelEvaluation
    apply congrArg (onDirections Y)
    funext y u v
    -- Both principal components are zero on the image of diₚ.
    refine removeCorrection (θ (q.proj (p,y))) (ωY y)
      (fun z => tangentD ℝ (T × Y.model) W q.proj (p,y) (0,z))
      ?_ (formula p y 0 0) ?_ u v
    · exact tangentZero (D := T × Y.model) (E := W) q.proj (p,y)
    · rw [map_zero]
      exact tangentZero (D := L) (E := Y.model)
        (fun k : ↥K => actionOnY Y K (k⁻¹) y) 1
  -- The forward direction of Lemma 4.21 supplies the pullbacks of η and
  -- proves that they determine a unique function on all vertical pairs.
  have red := (fiberwiseKahlerReduction B Y a (modelEvaluation Y ωY)
    hY K hK pres).1 R r
  constructor
  · intro s p _
    exact ⟨hframe p, (red.1 p.val p.property).symm⟩
  · intro w
    constructor
    · intro hw
      apply red.2.2.2 w
      intro p hp
      let b : ↥R := ⟨p,hp⟩
      exact (hw (B.base p) b (compat b).1).trans (hframe b)
    · intro hw
      subst w
      intro s p _
      exact (red.1 p.val p.property).trans (hframe p).symm

end NzLean.RelativelyKahlerFibrations.CouplingInReductionFrames

end
