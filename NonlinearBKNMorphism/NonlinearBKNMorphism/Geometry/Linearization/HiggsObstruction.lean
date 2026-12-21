import NonlinearBKNMorphism.Geometry.ClassicalBundles.Vector
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.DifferentiableColumns

/-!
# The antiholomorphic derivative of the linearized Higgs field

For a holomorphic graph and a holomorphic Higgs coefficient, only the
Christoffel term contributes. Both antiholomorphic partial derivatives
are needed, since the graph may move in the fiber.
-/

noncomputable section
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.LocalDolbeault

namespace NonlinearBKNMorphism.Linearization

universe u
variable {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

private theorem along_graph {M : B × V → V →L[ℂ] V} {u : B → V} {x : B}
    (hM : DifferentiableAt ℝ M (x,u x)) (hu : DifferentiableAt ℂ u x) (b : B) :
    delta false (fun t => M (t,u t)) x b =
      delta false (fun t => M (t,u x)) x b +
      delta false (fun z => M (x,z)) (u x) (fderiv ℂ u x b) := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hu.hasFDerivAt.restrictScalars ℝ)
  have hi := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (u x) x)
  have hj := (hasFDerivAt_const (𝕜 := ℝ) x (u x)).prodMk (hasFDerivAt_id (u x))
  have e (w : B) : fderiv ℝ (fun t => M (t,u t)) x w =
      fderiv ℝ (fun t => M (t,u x)) x w +
        fderiv ℝ (fun z => M (x,z)) (u x) (fderiv ℂ u x w) := by
    let f := fderiv ℂ u x
    have e₀ : fderiv ℝ (fun t => M (t,u t)) x w = fderiv ℝ M (x,u x) (w,f w) :=
      DFunLike.congr_fun (hM.hasFDerivAt.comp x h).fderiv w
    have e₁ : fderiv ℝ (fun t => M (t,u x)) x w = fderiv ℝ M (x,u x) (w,0) :=
      DFunLike.congr_fun (hM.hasFDerivAt.comp x hi).fderiv w
    have e₂ : fderiv ℝ (fun z => M (x,z)) (u x) (fderiv ℂ u x w) =
        fderiv ℝ M (x,u x) (0,f w) :=
      DFunLike.congr_fun (hM.hasFDerivAt.comp (u x) hj).fderiv (f w)
    rw [e₀,e₁,e₂,← map_add]
    simp
  unfold delta
  rw [e,e,map_smul (fderiv ℂ u x),splitC_add]

private theorem bar_zero {f : B → V} {x : B}
    (h : DifferentiableAt ℂ f x) (b : B) : delta false f x b = 0 :=
  DFunLike.congr_fun (dbar_eq_zero_of_differentiableAt h) b

variable {A : B × V → V →L[ℂ] V →L[ℂ] V} {F : B × V → V} {u : B → V} {x : B}

/-- The two terms in the obstruction, contracted with a fixed vertical vector
and an antiholomorphic direction on the base. -/
def higgsObstruction (A : B × V → V →L[ℂ] V →L[ℂ] V)
    (F : B × V → V) (u : B → V) (x : B) (a : V) (b : B) : V :=
  (delta false (fun t => A (t,u x) a) x b +
    delta false (fun z => A (x,z) a) (u x) (fderiv ℂ u x b)) (F (x,u x))

private theorem symbol_at (hA : DifferentiableAt ℝ A (x,u x)) (a : V) :
    DifferentiableAt ℝ (fun p => A p a) (x,u x) := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ V (V →L[ℂ] V) ℝ ℝ
  have hR := ContinuousLinearMap.differentiableAt (𝕜 := ℝ)
    (E := V →L[ℂ] V →L[ℂ] V) (F := V →L[ℝ] V →L[ℂ] V) (x := A (x,u x)) R
  have h := DifferentiableAt.comp (𝕜 := ℝ) (E := B × V)
    (F := V →L[ℂ] V →L[ℂ] V) (G := V →L[ℝ] V →L[ℂ] V) (x,u x) hR hA
  exact h.clm_apply (differentiableAt_const a)

private theorem contributions (hF : ContDiffAt ℂ 2 F (x,u x))
    (hu : DifferentiableAt ℂ u x) (hA : DifferentiableAt ℝ A (x,u x)) (a : V) :
    DifferentiableAt ℂ (fun t => verticalD F (t,u t) a) x ∧
    DifferentiableAt ℝ (fun t => A (t,u t) a (F (t,u t))) x := by
  have hu' := differentiableAt_id.prodMk hu
  have dg := (symbol_at hA a).comp x (hu'.restrictScalars ℝ)
  have df := (hF.differentiableAt two_ne_zero).comp x hu'
  exact ⟨(holomorphic_verticalD hF hu).clm_apply (differentiableAt_const a),
    ((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).differentiableAt.comp x dg).clm_apply
      (df.restrictScalars ℝ)⟩

/-- Equation `eq:theta_u_holom_obstruction`. The fiber antiholomorphic
partial already conjugates the graph derivative in its argument. -/
theorem linearHiggs_obstruction (hF : ContDiffAt ℂ 2 F (x,u x))
    (hu : DifferentiableAt ℂ u x) (hA : DifferentiableAt ℝ A (x,u x))
    (a : V) (b : B) :
    delta false (fun t => linearHiggs A F u t a) x b = higgsObstruction A F u x a b := by
  obtain ⟨hd,he⟩ := contributions hF hu hA a
  have du := differentiableAt_id.prodMk hu
  have dg := (symbol_at hA a).comp x (du.restrictScalars ℝ)
  change DifferentiableAt ℝ (fun t => A (t,u t) a) x at dg
  have df : DifferentiableAt ℂ (fun t => F (t,u t)) x :=
    (hF.differentiableAt two_ne_zero).comp x du
  have e : delta false (fun t => linearHiggs A F u t a) x b =
      delta false (fun t => verticalD F (t,u t) a) x b +
      delta false (fun t => A (t,u t) a (F (t,u t))) x b := by
    simp only [linearHiggs_apply,delta]
    rw [fderiv_fun_add (hd.restrictScalars ℝ) he,add_apply,add_apply,splitC_add]
  rw [e,bar_zero hd,zero_add,ClassicalBundles.Vector.delta_apply false dg
    (df.restrictScalars ℝ),bar_zero df,map_zero,add_zero,along_graph (symbol_at hA a) hu]
  rfl

/-- The obstruction detects holomorphicity of the entire endomorphism
in finite dimension. -/
theorem linearHiggs_holomorphic_iff [FiniteDimensional ℂ V]
    (hF : ContDiffAt ℂ 2 F (x,u x)) (hu : DifferentiableAt ℂ u x)
    (hA : DifferentiableAt ℝ A (x,u x)) :
    DifferentiableAt ℂ (linearHiggs A F u) x ↔ ∀ a b, higgsObstruction A F u x a b = 0 := by
  constructor
  · intro h a b
    rw [← linearHiggs_obstruction hF hu hA]
    exact bar_zero (h.clm_apply (differentiableAt_const a)) b
  intro h
  apply differentiableAt_of_columns
  intro a
  obtain ⟨hd,he⟩ := contributions hF hu hA a
  apply differentiableAt_of_dbar_eq_zero ((hd.restrictScalars ℝ).add he)
  apply ContinuousLinearMap.ext
  intro b
  exact (linearHiggs_obstruction hF hu hA a b).trans (h a b)

theorem higgsObstruction_zero (hz : F (x,u x) = 0) (a : V) (b : B) :
    higgsObstruction A F u x a b = 0 := by
  unfold higgsObstruction
  rw [hz,map_zero]

end NonlinearBKNMorphism.Linearization
