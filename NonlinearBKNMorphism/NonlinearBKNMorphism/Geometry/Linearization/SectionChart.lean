import NonlinearBKNMorphism.Geometry.Sections.FirstOrderCoordinates
import NonlinearBKNMorphism.Geometry.Linearization.SecondDerivative

/-!
# Comparing the intrinsic first derivative with the Wirtinger formulas

We use the real differential in the base chart of the given manifold. The
factor one half belongs to the coordinate readout of a complexified tangent,
exactly canceling the doubled real normalization in the first paper.
-/

noncomputable section
open TopologicalSpace Filter
open scoped Topology
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Linearization

set_option maxHeartbeats 900000

universe u v w z

variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)
  (u : SmoothSection B V P.f)

def sectionChart (g : X → W) (s : S) : B → W :=
  writtenInExtChartAt 𝓘(ℝ,B) 𝓘(ℝ,W) s (g ∘ u.map)

omit [NormedSpace ℂ W] in
theorem sectionChart_derivative (g : X → W) (s : S)
    (hg : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,W) g (u.map s)) :
    baseComponentD P u g s =
      (fderiv ℝ (sectionChart P u g s) (extChartAt 𝓘(ℝ,B) s s)).toLinearMap := by
  have h := hg.comp s ((u.smooth s).mdifferentiableAt (by simp))
  have hr : Set.range (𝓘(ℝ, B) : B → B) = Set.univ := Set.range_id
  unfold baseComponentD sectionChart
  rw [mfderiv, ite_eq_left h, hr, fderivWithin_univ]
  rfl

theorem sectionChart_delta (g : X → W) (s : S)
    (hg : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,W) g (u.map s)) (b : B) (p : Bool) :
    readCoord (baseComponentD P u g s) (if p then incl10 b else incl01 b) =
      delta p (sectionChart P u g s) (extChartAt 𝓘(ℝ,B) s s) b := by
  rw [sectionChart_derivative P u g s hg]
  cases p
  · rfl
  · change (2 : ℂ)⁻¹ • (_ + Complex.I •
      ((fderiv ℝ (sectionChart P u g s) (extChartAt 𝓘(ℝ,B) s s)) (-(Complex.I • b)))) = _
    rw [map_neg, smul_neg, ← sub_eq_add_neg]
    rfl

/-- Fiber coordinate as a function of the fixed base coordinates. -/
def graphValue (e : B → S) (g : X → W) (t : B) := g (u.map (e t))

/-- Base coordinate vector transported by the inverse chart. -/
def baseD (e : B → S) (t : B) : B →L[ℝ] B :=
  mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) e t

/-- Local chart data used along the section. Here e is the base
parametrization, g is the fiber coordinate and k decodes the product
coordinates. Only their pointwise properties used below are required. -/
structure AdaptedAt (e : B → S) (g : X → W) (k : B × W → X) (t : B) : Prop where
  base : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) e t
  complex : ∀ a, baseD e t (Complex.I • a) = Complex.I • baseD e t a
  fiber : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,W) g (u.map (e t))
  relative : VerticalCR P g (u.map (e t))
  decode : k (t,graphValue P u e g t) = u.map (e t)

variable (A : AlmostConnection P) (D : QuotientDbar P)

/-- Both derivatives are determined by the intrinsic quotient operators. -/
def intrinsic (p : Bool) (e : B → S) (g : X → W) (b t : B) :=
  let a := baseD e t b
  let L := fiberComponentD B V g (u.map (e t))
  if p then readCoord L (partialOp P u A (e t) a).val
  else readCoord L (dbar P u D (e t) ⟨incl01 a, a, rfl⟩).val

/-- A representative of the operator in the complexified tangent space.
The Cauchy–Riemann condition makes its coordinate independent of the choice. -/
def representative (p : Bool) (x : X) (a : B) : ComplexTangent B V x :=
  if p then Classical.choose ((P.T01 x).mkQ_surjective (A.sectionMap x a))
  else Classical.choose ((P.T01 x).mkQ_surjective (dbarLift P D x ⟨incl01 a, a, rfl⟩))

def coefficient (p : Bool) (e : B → S) (g : X → W) (k : B × W → X) (b : B)
    (y : B × W) :=
  readCoord (fiberComponentD B V g (k y))
    (representative P A D p (k y) (baseD e y.1 b))

variable {e : B → S} {g : X → W} {k : B × W → X} {t : B}

theorem graph_fderiv (h : AdaptedAt P u e g k t) (a : B) :
    fderiv ℝ (graphValue P u e g) t a = baseComponentD P u g (e t) (baseD e t a) := by
  have hc := h.fiber.comp (e t) ((u.smooth (e t)).mdifferentiableAt (by simp))
  have he := mfderiv_comp_apply t hc h.base a
  rw [mfderiv_eq_fderiv] at he
  exact he

/-- The derivative computed on an arbitrary fixed base chart agrees with
the manifold operator. This is pointwise throughout the chart, so it also
identifies the germs needed by the *second* derivative. -/
theorem intrinsic_eq_defect (h : AdaptedAt P u e g k t) (p : Bool) (b : B) :
    intrinsic P u A D p e g b t =
      defect p (coefficient P A D p e g k b) (graphValue P u e g) b t := by
  let a := baseD e t b
  have hr (q : Bool) :
      readCoord (baseComponentD P u g (e t)) (if q then incl10 a else incl01 a) =
      delta q (graphValue P u e g) t b := by
    rw [delta, graph_fderiv P u h, graph_fderiv P u h, h.complex]
    cases q
    · rfl
    · change (2 : ℂ)⁻¹ • (baseComponentD P u g (e t) a + Complex.I •
        (baseComponentD P u g (e t) (-(Complex.I • a)))) = _
      rw [map_neg, smul_neg, ← sub_eq_add_neg]
      rfl
  unfold defect coefficient
  rw [h.decode]
  cases p
  · have hz : (P.T01 (u.map (e t))).mkQ (representative P A D false (u.map (e t)) a) =
        dbarLift P D (u.map (e t)) ⟨incl01 a, a, rfl⟩ :=
      Classical.choose_spec ((P.T01 (u.map (e t))).mkQ_surjective _)
    rw [← hr false]
    exact dbar_local P u D g (e t) h.fiber h.relative a _ hz
  · have hz : (P.T01 (u.map (e t))).mkQ (representative P A D true (u.map (e t)) a) =
        A.sectionMap (u.map (e t)) a :=
      Classical.choose_spec ((P.T01 (u.map (e t))).mkQ_surjective _)
    rw [← hr true]
    exact partialOp_local P u A g (e t) h.fiber h.relative a _ hz

/-- Differentiability of the contracted lift in real variables and the
vertical Cauchy–Riemann condition (relative holomorphicity or lifting). -/
structure RelativeAt (Γ : B × W → W) (y : B × W) : Prop where
  real : DifferentiableAt ℝ Γ y
  fiber : DifferentiableAt ℂ (fun z => Γ (y.1,z)) y.2

omit [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] in
theorem pullbackD_congr {σ τ : B → W} (h : σ =ᶠ[𝓝 t] τ)
    (p : Bool) (C : B × W → W →L[ℂ] W →L[ℂ] W) (Γ : B × W → W)
    (f : B → W) (b : B) :
    pullbackD p C Γ f b σ t = pullbackD p C Γ f b τ t := by
  unfold pullbackD delta
  rw [h.fderiv_eq, h.eq_of_nhds]

variable [IsScalarTower ℝ ℂ W]

/-- Proposition `prop:curv_second_deriv` evaluated on the original
`ComplexFiberBundleOver`, `AlmostConnection` and `QuotientDbar`. The
adapted chart can be chosen anew at every point. In particular the input
forms in the left hand side are read from the intrinsic section operators,
not supplied as independent arrays of coefficients. -/
theorem intrinsic_second_derivative (p q : Bool) (b c : B)
    (C : B × W → W →L[ℂ] W →L[ℂ] W)
    (h : ∀ᶠ y in 𝓝 t, AdaptedAt P u e g k y)
    (hu : ContDiffAt ℝ 2 (graphValue P u e g) t)
    (hΓ : RelativeAt (coefficient P A D p e g k b) (t,graphValue P u e g t))
    (hΔ : RelativeAt (coefficient P A D q e g k c) (t,graphValue P u e g t))
    (hC : ∀ a d, C (t,graphValue P u e g t) a d = C (t,graphValue P u e g t) d a) :
    let f := graphValue P u e g
    let Γ := coefficient P A D p e g k b
    let Δ := coefficient P A D q e g k c
    pullbackD p C Γ f b (intrinsic P u A D q e g c) t -
      pullbackD q C Δ f c (intrinsic P u A D p e g b) t =
      -chartCurvature p q Γ Δ (t,f t) b c := by
  have he (r : Bool) (d : B) : intrinsic P u A D r e g d =ᶠ[𝓝 t]
      defect r (coefficient P A D r e g k d) (graphValue P u e g) d :=
    h.mono fun _ hy => intrinsic_eq_defect P u A D hy r d
  dsimp only
  rw [pullbackD_congr (he q c), pullbackD_congr (he p b)]
  exact curvature_second_derivative hu hΓ.real hΔ.real hΓ.fiber hΔ.fiber hC p q b c


/-- The (0,1) coefficient without supplying any (1,0) connection. -/
def dbarCoefficient (D : QuotientDbar P) (e : B → S) (g : X → W)
    (k : B × W → X) (b : B) (y : B × W) :=
  let a := baseD e y.1 b
  readCoord (fiberComponentD B V g (k y)) (Classical.choose
    ((P.T01 (k y)).mkQ_surjective (dbarLift P D (k y) ⟨incl01 a, a, rfl⟩)))

omit [IsScalarTower ℝ ℂ W] in
theorem coefficient_false (b : B) :
    coefficient P A D false e g k b = dbarCoefficient P D e g k b := rfl

/-- Proposition `prop:pseudo_curv_second_deriv` for the quotient Dolbeault
splitting of the first paper. Only a single Higgs coefficient is involved.
No (1,0) connection or torsion hypothesis occurs in this statement. -/
theorem intrinsic_pseudoCurvature11 (b : B) (θ : B × W → W)
    (C : B × W → W →L[ℂ] W →L[ℂ] W)
    (h : AdaptedAt P u e g k t) (hu : DifferentiableAt ℝ (graphValue P u e g) t)
    (hθ : RelativeAt θ (t,graphValue P u e g t)) :
    let f := graphValue P u e g
    let Γ := dbarCoefficient P D e g k b
    let a := baseD e t b
    let ξ := readCoord (fiberComponentD B V g (u.map (e t)))
      (dbar P u D (e t) ⟨incl01 a, a, rfl⟩).val
    (-pullbackD false C Γ f b (fun y => θ (y,f y)) t) +
        linearHiggs C θ f t ξ = mixedPseudo Γ θ (t,f t) b := by
  let a := baseD e t b
  let z := Classical.choose ((P.T01 (u.map (e t))).mkQ_surjective
    (dbarLift P D (u.map (e t)) ⟨incl01 a, a, rfl⟩))
  have hz : (P.T01 (u.map (e t))).mkQ z =
      dbarLift P D (u.map (e t)) ⟨incl01 a, a, rfl⟩ :=
    Classical.choose_spec ((P.T01 (u.map (e t))).mkQ_surjective _)
  have hδ : readCoord (baseComponentD P u g (e t)) (incl01 a) =
      delta false (graphValue P u e g) t b := by
    rw [delta, graph_fderiv P u h, graph_fderiv P u h, h.complex]
    rfl
  have hc : dbarCoefficient P D e g k b (t,graphValue P u e g t) =
      readCoord (fiberComponentD B V g (u.map (e t))) z := by
    exact congrArg (fun x => readCoord (fiberComponentD B V g x)
      (Classical.choose ((P.T01 x).mkQ_surjective (dbarLift P D x ⟨incl01 a,a,rfl⟩)))) h.decode
  dsimp only
  rw [dbar_local P u D g (e t) h.fiber h.relative a z hz, hδ, ← hc]
  exact pseudoCurvature11 hu hθ.real hθ.fiber _ C b

end NonlinearBKNMorphism.Linearization
