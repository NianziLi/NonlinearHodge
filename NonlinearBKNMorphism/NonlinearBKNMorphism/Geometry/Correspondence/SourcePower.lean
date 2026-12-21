import NonlinearBKNMorphism.Geometry.Correspondence.SourceVolume
import NonlinearBKNMorphism.Geometry.Correspondence.ChartVelocity
import NonlinearBKNMorphism.Analysis.Bochner.KahlerBalance
import Batteries.Tactic.OpenPrivate

/-!
# The penultimate power in smooth real coordinates on the source

The source carries a varying almost complex structure. A unitary
frame supplied by the identity graph suffices for all pointwise
exterior calculations. The resulting coefficients use only the source.
-/

open scoped Manifold ContDiff Topology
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
open Bochner (MetricTensor interleave wedgeEval)
open NzLean.DifferentialGeometry.Definition216


namespace SourcePower

open Bochner Coupling.Global Hamiltonian
open NzLean.RelativelyKahlerFibrations.Definition42
open private det_minusI from NonlinearBKNMorphism.Analysis.Bochner.KahlerBalance

def identity (P : ComplexFiberBundleOver B V X S Y) : SmoothMorphism P P where
  map := id
  smooth := contMDiff_id
  «over» := rfl

theorem idHolomorphic (P : ComplexFiberBundleOver B V X S Y) :
    (identity P).FiberwiseHolomorphic := by
  intro x v
  have h (w : verticalSpace B V P.f x) : (identity P).dv x w = w := by
    apply Subtype.ext
    rw [SmoothMorphism.dv_val]
    change (mfderiv 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) id x) w.val = w.val
    rw [mfderiv_id]
    rfl
  exact (h _).trans (congrArg (P.J x) (h v).symm)

variable (H : RealConnection B V P.f)
    (g₁ : FiberwiseKahlerMetric P)
    (h : (x : X) → Hermitian _ ((inducedJ P H).J x))
    {d : ℕ} (b : Module.Basis (Fin d) ℝ (B × V))
    (c : OpenPartialHomeomorph X (B × V))
    (cf : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c c.source)
    (ci : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c.symm c.target)

local notation "T" => B × V
local notation "N" => sourceDim B V
local notation "J₀" => TotalJ.J (inducedJ P H)
local notation "g₀" => bundleMetric H g₁ g₁ h
local notation "C₀" => SmoothMorphism.unitaryChart (identity P) g₀ (idHolomorphic P)
local notation "u₀" => SmoothMorphism.unitaryChart_isUnitaryFor (identity P) g₀ (idHolomorphic P)

theorem frame_eq (g₂ : FiberwiseKahlerMetric Q) (x : X) :
    (C₀).frame x = (sourceModel (bundleMetric H g₁ g₂ h) x).frame := rfl

/-- Smoothness is tested on the unshifted fundamental form. -/
def Regular : Prop :=
  ∃ Ω : Subfibrations.TwoForm T X, Subfibrations.SmoothTwo Ω ∧
    ∀ (x : X) (v w : T), (h x).fundamentalForm v w = val Ω x ![v,w]

/-- Matrix of minus the fundamental form pulled back by the inverse chart. -/
def skew (y : T) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => -(h (c.symm y)).fundamentalForm (D T T c.symm y (b i))
    (D T T c.symm y (b j))

/-- Weighted inverse coefficients with the factor N! in the volume. -/
def column (i j : Fin d) : T → ℝ :=
  KahlerMatrix.weighted (skew H h b c) (N).factorial i j

/-- Density of the real source metric in arbitrary coordinates. -/
def density (x : X) : ℝ :=
  let R := (D T T c.symm (c x)).toLinearMap
  (N).factorial * Real.sqrt |(LinearMap.BilinForm.toMatrix b
    (LinearMap.BilinForm.comp ((h x).realPart : LinearMap.BilinForm ℝ T) R R)).det|

private theorem negative (x : X) (v w : T) :
    -(h x).fundamentalForm v w = (h x).realPart (-((J₀) x v)) w := by
  change -((h x).form v w).im = ((h x).form (-((J₀) x v)) w).re
  have q (r t : RealT B V x) :
      -((h x).form r t).im = ((h x).form (-((J₀) x r)) t).re := by
    rw [(h x).symm (-((J₀) x r)) t, map_neg, (h x).linear_I, (h x).symm t r]
    simp
  exact q v w

private theorem skew_at (x : X) (hx : x ∈ c.source) (i j : Fin d) :
    skew H h b c (c x) i j =
      (h x).realPart (-((J₀) x (D T T c.symm (c x) (b i)))) (D T T c.symm (c x) (b j)) := by
  let r := D T T c.symm (c x)
  refine Eq.trans ?_ (negative H h x (r (b i)) (r (b j)))
  exact congrArg (fun z : X => -(h z).fundamentalForm (r (b i)) (r (b j))) (c.left_inv hx)

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [FiniteDimensional ℝ V] [T2Space X] [SecondCountableTopology X]
  [IsManifold 𝓘(ℝ,B × V) ∞ X] in
include cf ci in
private theorem inverse_chart (x : X) (hx : x ∈ c.source) :
    Function.LeftInverse (D T T c.symm (c x)).toLinearMap (D T T c x).toLinearMap :=
  fun v => DFunLike.congr_fun (anchor_at c x hx cf ci) v

include cf ci in
theorem root_density (x : X) (hx : x ∈ c.source) :
    ((N).factorial : ℝ) * KahlerMatrix.root (skew H h b c) (c x) = density H h b c x := by
  let L := (D T T c x).toLinearMap
  let R := (D T T c.symm (c x)).toLinearMap
  let J : T →ₗ[ℝ] T := (J₀) x
  let K := (L.comp (-J)).comp R
  have hr : Function.LeftInverse R L := inverse_chart c cf ci x hx
  have hl : Function.LeftInverse L R := chart_inverse c x hx cf ci
  have hj (v : T) : J (J v) = -v := (inducedJ P H).square x v
  have hk (v : T) : K (K v) = -v := by
    change L (-J (R (L (-J (R v))))) = _
    rw [hr, map_neg J, hj, neg_neg, map_neg, hl]
  let G := LinearMap.BilinForm.comp ((h x).realPart : LinearMap.BilinForm ℝ T) R R
  have he : skew H h b c (c x) =
      LinearMap.BilinForm.toMatrix b (LinearMap.BilinForm.comp G K LinearMap.id) := by
    ext i j
    rw [skew_at H h b c x hx i j, LinearMap.BilinForm.toMatrix_apply]
    change _ = (h x).realPart (R (L (-J (R (b i))))) (R (b j))
    rw [hr]
    rfl
  unfold KahlerMatrix.root
  rw [he, LinearMap.BilinForm.toMatrix_comp b b, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, LinearMap.det_toMatrix, LinearMap.det_toMatrix,
    LinearMap.det_id, mul_one, abs_mul, det_minusI K hk, one_mul]
  rfl

include cf ci in
theorem inverse_basis (x : X) (hx : x ∈ c.source) :
    let L := D T T c x
    skew H h b c (c x) *
      (Matrix.of fun j k => ∑ i, b.coord j (L ((C₀).realFrame x i)) *
        b.coord k (L ((J₀) x ((C₀).realFrame x i)))) = 1 := by
  let L := (D T T c x).toLinearMap
  let R := (D T T c.symm (c x)).toLinearMap
  let J : T →ₗ[ℝ] T := (J₀) x
  let G := LinearMap.BilinForm.comp ((h x).realPart : LinearMap.BilinForm ℝ T) (-J) LinearMap.id
  have he (v : T) : ∑ i, G v ((C₀).realFrame x i) • J ((C₀).realFrame x i) = v := by
    have hj (v : T) : J (J v) = -v := (inducedJ P H).square x v
    have h₀ : (∑ i, ((h x).form ((C₀).realFrame x i) (-J v)).re •
        (show T from (C₀).realFrame x i)) = -J v := (C₀).real_expansion u₀ x (-J v)
    have h₁ := congrArg J h₀
    rw [map_sum, map_neg, hj, neg_neg] at h₁
    refine Eq.trans ?_ h₁
    refine Finset.sum_congr rfl fun i _ => ?_
    have h₂ : G v ((C₀).realFrame x i) =
        ((h x).form ((C₀).realFrame x i) (-J v)).re := by
      exact (congrArg Complex.re ((h x).symm (-J v) ((C₀).realFrame x i))).trans
        (by simp)
    exact (congrArg (· • J ((C₀).realFrame x i)) h₂).trans
      (map_smul J (((h x).form ((C₀).realFrame x i) (-J v)).re)
        (show T from (C₀).realFrame x i)).symm
  have hM : skew H h b c (c x) = Matrix.of fun i j => G (R (b i)) (R (b j)) := by
    ext i j
    rw [skew_at H h b c x hx i j]
    rfl
  dsimp only
  rw [hM]
  exact inverse_matrix b L R (inverse_chart c cf ci x hx) (chart_inverse c x hx cf ci)
    _ _ G he


include cf ci g₁ in
theorem nonsingular (y : T) (hy : y ∈ c.target) : (skew H h b c y).det ≠ 0 := by
  have q := Matrix.det_ne_zero_of_right_inverse
    (inverse_basis H g₁ h b c cf ci _ (c.map_target hy))
  rwa [c.right_inv hy] at q

include cf ci g₁ in
theorem density_pos (x : X) (hx : x ∈ c.source) : 0 < density H h b c x := by
  rw [← root_density H h b c cf ci x hx]
  exact mul_pos (by positivity) (Real.sqrt_pos.mpr
    (abs_pos.mpr (nonsingular H g₁ h b c cf ci _ (c.map_source hx))))

variable [FiniteDimensional ℝ B]

theorem Regular.continuous (hΩ : Regular H h) :
    ContinuousForm (B × V) (fun x => (h x).fundamentalForm) := by
  obtain ⟨Ω,hΩ,he⟩ := hΩ
  have he' : (fun x => (h x).fundamentalForm) =
      (fun x => bilinear («T» := T) (val Ω x)) := by
    funext x
    exact LinearMap.ext fun v => LinearMap.ext fun w => he x v w
  rw [he']
  exact continuousForm_of_smooth hΩ

include ci in
theorem skew_smooth (hΩ : Regular H h) (y : T) (hy : y ∈ c.target) (i j : Fin d) :
    ContDiffAt ℝ 1 (fun z => skew H h b c z i j) y := by
  obtain ⟨Ω,hΩ,he⟩ := hΩ
  have h₁ := (regularity_plot hΩ c.open_target ci).1.contDiffAt (c.open_target.mem_nhds hy)
  have q := (ContinuousAlternatingMap.apply ℝ T ℝ ![b i,b j]).contDiff.contDiffAt.comp y h₁
  apply (q.neg.of_le (by simp)).congr_of_eventuallyEq
  filter_upwards with z
  change -(h (c.symm z)).fundamentalForm _ _ = -(plot Ω c.symm z ![b i,b j])
  rw [he, plot_eval]

include cf ci g₁ in
theorem column_smooth (hΩ : Regular H h) (i j : Fin d) (y : T) (hy : y ∈ c.target) :
    ContDiffAt ℝ 1 (column H h b c i j) y :=
  KahlerMatrix.smooth_weighted (skew_smooth H h b c ci hΩ y hy)
    (nonsingular H g₁ h b c cf ci y hy) _ i j

omit [FiniteDimensional ℝ B] in
include cf ci in
theorem column_inverse (x : X) (hx : x ∈ c.source) (M : T →L[ℝ] T →L[ℝ] ℝ) :
    (density H h b c x)⁻¹ * (∑ i, ∑ j, column H h b c i j (c x) * M (b i) (b j)) =
      ∑ i, (M (D T T c x ((C₀).frame x i)) (D T T c x ((J₀) x ((C₀).frame x i))) -
        M (D T T c x ((J₀) x ((C₀).frame x i))) (D T T c x ((C₀).frame x i))) := by
  have hw : (density H h b c x)⁻¹ * (∑ i, ∑ j, column H h b c i j (c x) * M (b i) (b j)) =
      ∑ i, ∑ j, (skew H h b c (c x))⁻¹ i j * M (b i) (b j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold column KahlerMatrix.weighted
    rw [← mul_assoc ((N).factorial : ℝ), root_density H h b c cf ci x hx,
      mul_assoc, inv_mul_cancel_left₀ (density_pos H g₁ h b c cf ci x hx).ne']
  let L := D T T c x
  let R : T →ₗ[ℝ] T →ₗ[ℝ] ℝ :=
    ContinuousLinearMap.coeLM ℝ |>.comp M.toLinearMap
  have he := expand_pair b LinearMap.id LinearMap.id (fun _ => rfl)
    (fun i => L ((C₀).realFrame x i)) (fun i => L ((J₀) x ((C₀).realFrame x i))) R
  simp only [LinearMap.id_apply] at he
  rw [hw, Matrix.inv_eq_right_inv (inverse_basis H g₁ h b c cf ci x hx)]
  refine he.symm.trans ?_
  have hn (v : RealT B V x) : L (-v) = -L v := map_neg L (show T from v)
  simp only [Fintype.sum_sum_type, GraphChart.realFrame, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply, (inducedJ P H).square, hn, map_neg, Finset.sum_neg_distrib,
    ← sub_eq_add_neg, Finset.sum_sub_distrib]
  rfl


/-- The product of two coordinate one-forms on the real source. -/
def coordinatePair (x : X) (i j : Fin d) (v w : T) : ℝ :=
  let L := D T T c x
  b.coord i (L v) * b.coord j (L w) - b.coord i (L w) * b.coord j (L v)

/-- The coefficient of dxⁱ ∧ dxʲ ∧ Ω^(N−1), with the orientation
defined by the original top power. -/
def powerComponent (i j : Fin d) (y : T) : ℝ :=
  let x := c.symm y
  let v := fun a => D T T c.symm y (b a)
  let vol := wedgeEval v ((C₀).sourceTop g₀ x)
  wedgeEval v ((C₀).sourceExterior g₀ x (coordinatePair b c x i j) *
    (C₀).sourceOmega g₀ x ^ (N-1)) / vol * |vol|

/-- The components of the exterior differential of the penultimate
power, evaluated in every smooth real coordinate system. -/
def Closed : Prop :=
  ∀ c : OpenPartialHomeomorph X T,
    ContMDiffOn 𝓘(ℝ,T) 𝓘(ℝ,T) ∞ c c.source →
    ContMDiffOn 𝓘(ℝ,T) 𝓘(ℝ,T) ∞ c.symm c.target →
    ∀ y ∈ c.target, ∀ j,
      ∑ i, fderiv ℝ (powerComponent H g₁ h b c i j) y (b i) = 0

theorem top_density (x : X) :
    |wedgeEval (fun a => D T T c.symm (c x) (b a)) ((C₀).sourceTop g₀ x)| =
      density H h b c x := by
  have hd : d = 2 * N := by
    have eq := Module.finrank_eq_card_basis b
    rw [Fintype.card_fin] at eq
    rw [← eq, Module.finrank_prod]
    exact (C₀).real_dimension ⟨g₀,u₀⟩ x
  subst d
  rw [(C₀).sourceTop_gram u₀]
  unfold density
  congr 4
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  rfl

omit [FiniteDimensional ℝ B] in
include cf ci in
theorem coordinate_contraction (x : X) (hx : x ∈ c.source) (i j : Fin d) :
    ∑ r, coordinatePair b c x i j ((C₀).frame x r) ((J₀) x ((C₀).frame x r)) =
      (skew H h b c (c x))⁻¹ i j := by
  have hn (v : RealT B V x) : D T T c x (-v) = -D T T c x v := map_neg (D T T c x) (show T from v)
  rw [Matrix.inv_eq_right_inv (inverse_basis H g₁ h b c cf ci x hx)]
  simp only [Matrix.of_apply, Fintype.sum_sum_type, GraphChart.realFrame, Sum.elim_inl,
    Sum.elim_inr, Function.comp_apply, (inducedJ P H).square, hn, map_neg, mul_neg,
    Finset.sum_neg_distrib, coordinatePair, Finset.sum_add_distrib, sub_eq_add_neg]

include cf ci in
theorem column_eq_power (hn : 0 < N) (y : T) (hy : y ∈ c.target) (i j : Fin d) :
    column H h b c i j y = N * powerComponent H g₁ h b c i j y := by
  let x := c.symm y
  have hx : x ∈ c.source := c.map_target hy
  have he : c x = y := c.right_inv hy
  have hh := top_density H g₁ h b c x
  rw [he] at hh
  have hp := (abs_pos.mp (hh.symm ▸ density_pos H g₁ h b c cf ci x hx))
  have q := coordinate_contraction H g₁ h b c cf ci x hx i j
  rw [he] at q
  have ht : (C₀).sourceExterior g₀ x (coordinatePair b c x i j) *
      (C₀).sourceOmega g₀ x ^ (N - 1) =
      ((skew H h b c y)⁻¹ i j / N) • (C₀).sourceTop g₀ x := by
    rw [← q, GraphChart.sourceTop, (C₀).sourceOmega_eq u₀]
    exact Bochner.wedge_trace ((C₀).firstDual g₀ x) ((C₀).secondDual g₀ x) hn _ _ _ _ _
  have hρ := root_density H h b c cf ci x hx
  rw [he] at hρ
  unfold powerComponent
  dsimp only
  rw [ht, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hp, hh, ← hρ]
  unfold column KahlerMatrix.weighted
  have hn' : (N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

include cf ci in
/-- Regularity holds for the exterior coefficients themselves, even
when the unitary bases have only been chosen pointwise. -/
theorem powerComponent_smooth (hn : 0 < N) (hΩ : Regular H h)
    (i j : Fin d) (y : T) (hy : y ∈ c.target) :
    ContDiffAt ℝ 1 (powerComponent H g₁ h b c i j) y := by
  have hd := column_smooth H g₁ h b c cf ci hΩ i j y hy
  apply (hd.div_const (N : ℝ)).congr_of_eventuallyEq
  filter_upwards [c.open_target.mem_nhds hy] with z hz
  rw [column_eq_power H g₁ h b c cf ci hn z hz i j]
  field_simp

include cf ci in
theorem column_divergence_iff (hn : 0 < N) (y : T) (hy : y ∈ c.target) (j : Fin d) :
    ∑ i, fderiv ℝ (column H h b c i j) y (b i) = 0 ↔
    ∑ i, fderiv ℝ (powerComponent H g₁ h b c i j) y (b i) = 0 := by
  have he (i : Fin d) : column H h b c i j =ᶠ[𝓝 y]
      (N : ℝ) • powerComponent H g₁ h b c i j :=
    (c.open_target.eventually_mem hy).mono fun z hz => column_eq_power H g₁ h b c cf ci hn z hz i j
  have h' (i) := (he i).fderiv_eq (𝕜 := ℝ)
  simp_rw [h', fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact mul_eq_zero_iff_left (show (N : ℝ) ≠ 0 by exact_mod_cast hn.ne')

include cf ci in
theorem column_closed (hn : 0 < N) (hd : Closed H g₁ h b)
    (y : T) (hy : y ∈ c.target) (j : Fin d) :
    ∑ i, fderiv ℝ (column H h b c i j) y (b i) = 0 :=
  (column_divergence_iff H g₁ h b c cf ci hn y hy j).mpr (hd c cf ci y hy j)

end SourcePower
end
end NonlinearBKNMorphism.Graphs
