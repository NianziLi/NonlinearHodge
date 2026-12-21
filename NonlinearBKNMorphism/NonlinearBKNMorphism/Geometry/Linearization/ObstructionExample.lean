import NonlinearBKNMorphism.Geometry.Linearization.HiggsObstruction
import NonlinearBKNMorphism.Examples.Morphisms.Scaling
import NonlinearBKNMorphism.Geometry.Graphs.AdaptedComplex
import NonlinearBKNMorphism.Geometry.Graphs.ChartRegularity
import NonlinearBKNMorphism.Geometry.Sections.FirstOrder
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A holomorphic section with nonholomorphic linearization

On the product of two complex lines take the diagonal section, the
constant translation Higgs field and the metric of weight exp(|z|²)
in the fiber tangent frame. Its Chern coefficient is the conjugate
coordinate. The linearized field has antiholomorphic derivative one.
-/

noncomputable section
open scoped Manifold ContDiff ComplexConjugate
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle
open NonlinearHodge.PaperGeometry.LocalDolbeault
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Graphs.Line.Obstruction
open ComplexCoordinates

private theorem realD_id {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    realD E E id x v = v := by
  unfold realD
  rw [mfderiv_id]
  rfl

/-- The standard holomorphic product coordinates, with the prescribed
relative complex structure and holomorphic projection. -/
def atlas : BaseCover total where
  atPoint _ :=
    { e := OpenPartialHomeomorph.refl Plane
      forward := fun _ _ => contMDiffAt_id
      inverse := fun _ _ => contMDiffAt_id
      cr := by
        intro x _ v
        change realD Plane Plane id x (Complex.I • v) = Complex.I • realD Plane Plane id x v
        rw [realD_id,realD_id] }
  mem _ := Set.mem_univ _
  projects _ _ _ := ⟨Set.mem_univ _,rfl⟩

theorem atlas_smooth : atlas.toCover.Smooth :=
  fun _ => contMDiff_id.contMDiffOn

def translation : HiggsTensor bundle where
  theta x := (coord x).symm.toLinearMap
  linear_I _ _ := rfl

theorem read_field (x : Plane) (s b : ℂ) :
    (atlas.atPoint x).field (translation.contraction s b) = fun _ => (0,b) := by
  funext p
  change realD Plane Plane id p (0, realD ℂ ℂ id p.1 b) = (0,b)
  rw [realD_id,realD_id]

theorem integrable : translation.Integrable atlas.toCover where
  hol x s p _ _ b := by
    rw [read_field]
    exact differentiableAt_const _
  commute x s p _ _ b b' := by
    rw [read_field,read_field]
    simp [VectorField.lieBracket]

def diagonal : SmoothSection ℂ ℂ bundle.f where
  map s := (s,s)
  smooth := contMDiff_iff_contDiff.mpr (contDiff_id.prodMk contDiff_id)
  right _ := rfl

theorem diagonal_holomorphic : Differentiable ℂ diagonal.map :=
  differentiable_id.prodMk differentiable_id

def weight (p : Plane) : ℝ := Real.exp (Complex.normSq p.2)

theorem weight_pos (p : Plane) : 0 < weight p := Real.exp_pos _

theorem weight_smooth : ContDiff ℝ ∞ weight := by
  have h : weight = fun p : Plane => Real.exp ((p.2 * conj p.2).re) := by
    funext p
    simp [weight,Complex.mul_conj]
  rw [h]
  exact (Complex.reCLM.contDiff.comp
    (contDiff_snd.mul (Complex.conjCLE.contDiff.comp contDiff_snd))).exp

/-- The Christoffel form of the Chern connection in the global frame. -/
def symbol (p : Plane) : ℂ →L[ℂ] ℂ →L[ℂ] ℂ :=
  conj p.2 • ContinuousLinearMap.mul ℂ ℂ

theorem symbol_apply (p : Plane) (a d : ℂ) : symbol p a d = conj p.2 * (a * d) := rfl

theorem symbol_smooth : ContDiff ℝ ∞ symbol :=
  by
    let L : ℂ →L[ℂ] ℂ →L[ℂ] ℂ →L[ℂ] ℂ :=
      (ContinuousLinearMap.id ℂ ℂ).smulRight (ContinuousLinearMap.mul ℂ ℂ)
    have h := ContinuousLinearMap.contDiff (𝕜 := ℂ) (E := ℂ) (F := ℂ →L[ℂ] ℂ →L[ℂ] ℂ)
      (n := ∞) L
    exact (h.restrict_scalars ℝ).comp (Complex.conjCLE.contDiff.comp contDiff_snd)

theorem symbol_symmetric (p : Plane) (a b : ℂ) : symbol p a b = symbol p b a := by
  simp only [symbol_apply,mul_comm a b]

theorem chern (s z a d : ℂ) :
    symbol (s,z) a d =
      delta true (fun w => (Real.log (weight (s,w)) : ℂ)) z a * d := by
  have e : (fun w => (Real.log (weight (s,w)) : ℂ)) = fun w => w * conj w := by
    funext w
    rw [weight,Real.log_exp,Complex.mul_conj]
  have h := (hasFDerivAt_id (𝕜 := ℝ) z).mul Complex.conjCLE.hasFDerivAt
  have f (w : ℂ) : fderiv ℝ (fun a => a * conj a) z w = z * conj w + conj z * w :=
    DFunLike.congr_fun h.fderiv w
  rw [symbol_apply,e,delta,f,f]
  simp only [splitC,↓reduceIte,coeff10,smul_eq_mul,map_mul,Complex.conj_I]
  linear_combination ((conj z * a - z * conj a) * d / 2) * Complex.I_mul_I

/-- The contraction is read from the actual Higgs field in the global
coordinate. The graph is read from the smooth right inverse. -/
def coefficient (p : Plane) : ℂ := ((atlas.atPoint 0).field (translation.contraction 0 1) p).2

def graph (s : ℂ) := (diagonal.map s).2

theorem coefficient_eq : coefficient = fun _ => (1 : ℂ) := by
  unfold coefficient
  rw [read_field]

def matrix : ℂ → ℂ →L[ℂ] ℂ := linearHiggs symbol coefficient graph

theorem matrix_at_one (s : ℂ) : matrix s 1 = conj s := by
  rw [matrix,linearHiggs_apply,coefficient_eq]
  simp [verticalD,symbol_apply,graph,diagonal]

theorem bar_conj (s : ℂ) : delta false (fun z : ℂ => conj z) s 1 = 1 := by
  have e : fderiv ℝ (fun z : ℂ => conj z) s = Complex.conjCLE.toContinuousLinearMap :=
    Complex.conjCLE.hasFDerivAt.fderiv
  rw [delta,e]
  change (2 : ℂ)⁻¹ * (conj 1 + Complex.I * conj (Complex.I * 1)) = 1
  simp [Complex.I_mul_I]
  norm_num

theorem derivative (s : ℂ) : delta false (fun t => matrix t 1) s 1 = 1 := by
  rw [show (fun t => matrix t 1) = fun t => conj t from funext matrix_at_one,bar_conj]

theorem nonholomorphic (s : ℂ) : ¬ DifferentiableAt ℂ matrix s := by
  intro h
  have h₁ := dbar_eq_zero_of_differentiableAt (h.clm_apply (differentiableAt_const (1 : ℂ)))
  have h₂ : delta false (fun t => matrix t 1) s 1 = 0 := DFunLike.congr_fun h₁ 1
  exact one_ne_zero ((derivative s).symm.trans h₂)

theorem obstruction_nonzero (s : ℂ) : higgsObstruction symbol coefficient graph s 1 1 = 1 := by
  have hc : ContDiffAt ℂ 2 coefficient (s,graph s) := coefficient_eq.symm ▸ contDiffAt_const
  have hg : DifferentiableAt ℂ graph s := differentiableAt_id
  rw [← linearHiggs_obstruction hc hg (symbol_smooth.differentiable (by simp) _)]
  exact derivative s

end NonlinearBKNMorphism.Graphs.Line.Obstruction
