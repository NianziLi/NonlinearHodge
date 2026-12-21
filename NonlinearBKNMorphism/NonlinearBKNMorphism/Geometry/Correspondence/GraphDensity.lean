import NonlinearBKNMorphism.Geometry.Correspondence.GraphVolume
import NonlinearBKNMorphism.Analysis.Integration.BalancedDensity

/-!
# The Jacobian for horizontal integration

In coordinates projecting to a base chart the Jacobian is the base
Jacobian divided by the square root of the vertical determinant. We
derive positivity from nondegeneracy and prove its transformation law
using the two diagonal blocks of the differential.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.GraphVolume

open MeasureTheory Filter Bochner Coupling Coupling.Global
open scoped Manifold ContDiff Topology

variable {B V X S : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The lower right block of the tangent map. -/
def fiberBlock (L : B × V →L[ℝ] B × V) : V →ₗ[ℝ] V :=
  (LinearMap.snd ℝ B V).comp (L.toLinearMap.comp (LinearMap.inr ℝ B V))

theorem block_det [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]
    (L : B × V →L[ℝ] B × V) (T : B →L[ℝ] B) (h : ∀ u, (L u).1 = T u.1) :
    L.det = T.det * LinearMap.det (fiberBlock L) := by
  let b := Module.finBasis ℝ B
  let e := Module.finBasis ℝ V
  let R := (LinearMap.snd ℝ B V).comp (L.toLinearMap.comp (LinearMap.inl ℝ B V))
  have he : LinearMap.toMatrix (b.prod e) (b.prod e) L.toLinearMap =
      Matrix.fromBlocks (LinearMap.toMatrix b b T.toLinearMap) 0
        (LinearMap.toMatrix b e R) (LinearMap.toMatrix e e (fiberBlock L)) := by
    ext (i|i) (j|j) <;>
      simp [LinearMap.toMatrix_apply, Module.Basis.prod_apply, h, R, fiberBlock]
  have hd := congrArg Matrix.det he
  rw [Matrix.det_fromBlocks_zero₁₂, LinearMap.det_toMatrix, LinearMap.det_toMatrix,
    LinearMap.det_toMatrix] at hd
  exact hd

/-- Standard vertical coordinates on the kernel of the product projection. -/
def fiberBasis {k : ℕ} (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (e : Module.Basis (Fin k) ℝ V) :
    Module.Basis (Fin k) ℝ (LinearMap.ker (ContinuousLinearMap.fst ℝ B V).toLinearMap) :=
  e.map {
    toFun v := ⟨(0,v), rfl⟩
    invFun v := v.val.2
    left_inv _ := rfl
    right_inv v := Subtype.ext (Prod.ext (Eq.symm v.property) rfl)
    map_add' _ _ := Subtype.ext (Prod.ext (zero_add _).symm rfl)
    map_smul' _ _ := Subtype.ext (Prod.ext (smul_zero _).symm rfl) }

variable [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace X] [ChartedSpace (B × V) X]
    [MeasurableSpace B] [MeasurableSpace S]
    {σ : Measure S} {τ : Measure B} {A : VolumeAtlas σ τ} {f : X → S}

local notation "E" => B × V
local notation "Iₑ" => 𝓘(ℝ, B × V)

/-- A cover in submersion coordinates, before a measure on the total
space has been chosen. -/
structure Projecting (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : VolumeAtlas σ τ) (f : X → S) [ChartedSpace (B × V) X] where
  idx : X → Fin A.count
  c : X → OpenPartialHomeomorph X (B × V)
  mem : ∀ i, i ∈ (c i).source
  forward : ∀ i, ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ (c i) (c i).source
  inverse : ∀ i, ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ (c i).symm (c i).target
  maps : ∀ i x, x ∈ (c i).source → f x ∈ (A.patch (idx i)).chart.source
  projects : ∀ i x, x ∈ (c i).source → (c i x).1 = (A.patch (idx i)).chart (f x)

namespace Projecting

variable (C : Projecting V A f) (hf : MDifferentiable 𝓘(ℝ, B × V) 𝓘(ℝ,B) f)

theorem forward_diff (i x : X) (hx : x ∈ (C.c i).source) :
    MDifferentiableAt Iₑ Iₑ (C.c i) x :=
  ((C.forward i).contMDiffAt ((C.c i).open_source.mem_nhds hx)).mdifferentiableAt (by simp)

theorem inverse_diff (i x : X) (hx : x ∈ (C.c i).source) :
    MDifferentiableAt Iₑ Iₑ (C.c i).symm (C.c i x) :=
  ((C.inverse i).contMDiffAt ((C.c i).open_target.mem_nhds
    ((C.c i).map_source hx))).mdifferentiableAt (by simp)

theorem reverse (i x : X) (hx : x ∈ (C.c i).source) (u : E) :
    D E E (C.c i).symm (C.c i x) (D E E (C.c i) x u) = u := by
  have hl : (C.c i).symm ∘ (C.c i) =ᶠ[𝓝 x] id :=
    ((C.c i).open_source.eventually_mem hx).mono fun _ ht => (C.c i).left_inv ht
  have he := hl.mfderiv_eq (I := Iₑ) (I' := Iₑ)
  rw [mfderiv_comp x (C.inverse_diff i x hx) (C.forward_diff i x hx), mfderiv_id] at he
  exact DFunLike.congr_fun he u

theorem direct (i x : X) (hx : x ∈ (C.c i).source) (u : E) :
    D E E (C.c i) x (D E E (C.c i).symm (C.c i x) u) = u := by
  let c := C.c i
  have hr : c ∘ c.symm =ᶠ[𝓝 (c x)] id :=
    (c.open_target.eventually_mem (c.map_source hx)).mono fun _ ht => c.right_inv ht
  have hd : MDifferentiableAt Iₑ Iₑ c (c.symm (c x)) := by
    rw [c.left_inv hx]
    exact C.forward_diff i x hx
  have he := hr.mfderiv_eq (I := Iₑ) (I' := Iₑ)
  rw [mfderiv_comp _ hd (C.inverse_diff i x hx), mfderiv_id] at he
  have he' : D E E c (c.symm (c x)) (D E E c.symm (c x) u) = u := DFunLike.congr_fun he u
  rwa [c.left_inv hx] at he'

include hf in
theorem projection (i x : X) (hx : x ∈ (C.c i).source) (u : E) :
    (D E E (C.c i) x u).1 =
      D B B (A.patch (C.idx i)).chart (f x) (D E B f x u) := by
  let π := ContinuousLinearMap.fst ℝ B V
  have eq : π ∘ (C.c i) =ᶠ[𝓝 x] (A.patch (C.idx i)).chart ∘ f :=
    ((C.c i).open_source.eventually_mem hx).mono (C.projects i)
  have he := eq.mfderiv_eq (I := Iₑ) (I' := 𝓘(ℝ,B))
  rw [mfderiv_comp _ π.differentiableAt.mdifferentiableAt (C.forward_diff i x hx),
    mfderiv_eq_fderiv, π.fderiv,
    mfderiv_comp _ (A.chart_diff _ _ (C.maps i x hx)) (hf x)] at he
  exact DFunLike.congr_fun he u

include hf in
theorem back_projection (i x : X) (hx : x ∈ (C.c i).source) (u : E) :
    D E B f x (D E E (C.c i).symm (C.c i x) u) =
      D B B (A.patch (C.idx i)).chart.symm ((A.patch (C.idx i)).chart (f x)) u.1 := by
  rw [← reverse_chart A (C.idx i) (f x) (C.maps i x hx) (D E B f x _),
    ← C.projection hf i x hx, C.direct i x hx]

variable (Ω : Subfibrations.TwoForm (B × V) X) {k : ℕ} (e : Module.Basis (Fin k) ℝ V)

/-- The local alternating form on the vertical coordinates. -/
def vertical (i x : X) : LinearMap.BilinForm ℝ V :=
  LinearMap.BilinForm.comp (Hamiltonian.bilinear (plot Ω (C.c i).symm (C.c i x)))
    (LinearMap.inr ℝ B V) (LinearMap.inr ℝ B V)

theorem vertical_eval (i x : X) (hx : x ∈ (C.c i).source) (v w : V) :
    C.vertical Ω i x v w = val Ω x ![D E E (C.c i).symm (C.c i x) (0,v),
      D E E (C.c i).symm (C.c i x) (0,w)] := by
  change plot Ω (C.c i).symm (C.c i x) ![(0,v),(0,w)] = _
  rw [plot_eval, (C.c i).left_inv hx]

theorem vertical_skew (i x : X) (v w : V) :
    C.vertical Ω i x v w = -C.vertical Ω i x w v :=
  swap_two (plot Ω (C.c i).symm (C.c i x)) (0,v) (0,w)

variable (nd : ∀ x u, D (B × V) B f x u = 0 →
  (∀ w, D (B × V) B f x w = 0 → val Ω x ![u,w] = 0) → u = 0)

include hf nd in
theorem vertical_nondegenerate (i x : X) (hx : x ∈ (C.c i).source) :
    (C.vertical Ω i x).Nondegenerate := by
  have left (u : V) (hu : ∀ v, C.vertical Ω i x u v = 0) : u = 0 := by
    have eq : D E E (C.c i).symm (C.c i x) (0,u) = 0 := by
      refine nd x _ ?_ ?_
      · rw [C.back_projection hf i x hx]
        exact map_zero _
      · intro w hw
        have he : (0, (D E E (C.c i) x w).2) = D E E (C.c i) x w := by
          refine Prod.ext ?_ rfl
          rw [C.projection hf i x hx, hw, map_zero]
        have h := hu (D E E (C.c i) x w).2
        rw [C.vertical_eval Ω i x hx, he, C.reverse i x hx] at h
        exact h
    have h := C.direct i x hx (0,u)
    rw [eq, map_zero] at h
    exact congrArg Prod.snd h.symm
  refine ⟨left, fun u hu => left u fun v => ?_⟩
  rw [C.vertical_skew, hu v, neg_zero]

def matrix (i x : X) := LinearMap.BilinForm.toMatrix e (C.vertical Ω i x)

theorem matrix_eq (i x : X) :
    C.matrix Ω e i x = verticalMatrix (fun j => (fiberBasis B e j).val)
      (plot Ω (C.c i).symm (C.c i x)) := by
  ext j l
  rw [matrix, LinearMap.BilinForm.toMatrix_apply]
  rfl

include hf nd in
theorem det_pos (i x : X) (hx : x ∈ (C.c i).source) :
    0 < (C.matrix Ω e i x).det := by
  apply PositiveBivector.skew_det_pos
  · ext j l
    rw [Matrix.transpose_apply, Matrix.neg_apply, matrix, LinearMap.BilinForm.toMatrix_apply,
      LinearMap.BilinForm.toMatrix_apply]
    exact C.vertical_skew Ω i x _ _
  · exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero e).mp
      (C.vertical_nondegenerate hf Ω nd i x hx)

private theorem chart_deriv {R T : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [TopologicalSpace T] [ChartedSpace R T] (p q : OpenPartialHomeomorph T R) (x : T)
    (hx : x ∈ p.source) (hp : MDifferentiableAt 𝓘(ℝ,R) 𝓘(ℝ,R) p.symm (p x))
    (hq : MDifferentiableAt 𝓘(ℝ,R) 𝓘(ℝ,R) q x) :
    DifferentiableAt ℝ (q ∘ p.symm) (p x) ∧ ∀ u,
      fderiv ℝ (q ∘ p.symm) (p x) u = D R R q x (D R R p.symm (p x) u) := by
  have hq' : MDifferentiableAt 𝓘(ℝ,R) 𝓘(ℝ,R) q (p.symm (p x)) := by
    rw [p.left_inv hx]
    exact hq
  refine ⟨mdifferentiableAt_iff_differentiableAt.mp (hq'.comp (p x) hp), ?_⟩
  intro u
  have eq := mfderiv_comp (p x) hq' hp
  rw [mfderiv_eq_fderiv] at eq
  have he : fderiv ℝ (q ∘ p.symm) (p x) u =
      D R R q (p.symm (p x)) (D R R p.symm (p x) u) := DFunLike.congr_fun eq u
  rwa [p.left_inv hx] at he

def change (i j x : X) := fderiv ℝ (C.c j ∘ (C.c i).symm) (C.c i x)
def baseChange (i j x : X) :=
  fderiv ℝ ((A.patch (C.idx j)).chart ∘ (A.patch (C.idx i)).chart.symm)
    ((A.patch (C.idx i)).chart (f x))

theorem diff (i j x : X) (hi : x ∈ (C.c i).source) (hj : x ∈ (C.c j).source) :
    DifferentiableAt ℝ (C.c j ∘ (C.c i).symm) (C.c i x) :=
  (chart_deriv _ _ x hi (C.inverse_diff i x hi) (C.forward_diff j x hj)).1

theorem change_apply (i j x : X) (hi : x ∈ (C.c i).source) (hj : x ∈ (C.c j).source) (u : E) :
    C.change i j x u = D E E (C.c j) x (D E E (C.c i).symm (C.c i x) u) :=
  (chart_deriv _ _ x hi (C.inverse_diff i x hi) (C.forward_diff j x hj)).2 u

include hf in
theorem change_fst (i j x : X) (hi : x ∈ (C.c i).source) (hj : x ∈ (C.c j).source) (u : E) :
    (C.change i j x u).1 = C.baseChange i j x u.1 := by
  rw [C.change_apply i j x hi hj, C.projection hf j x hj, C.back_projection hf i x hi]
  exact ((chart_deriv (A.patch (C.idx i)).chart (A.patch (C.idx j)).chart (f x) (C.maps i x hi)
    (A.inverse_diff _ _ ((A.patch (C.idx i)).chart.map_source (C.maps i x hi)))
    (A.chart_diff _ _ (C.maps j x hj))).2 u.1).symm

include hf in
theorem vertical_change (i j x : X) (hi : x ∈ (C.c i).source) (hj : x ∈ (C.c j).source) :
    C.vertical Ω i x = (C.vertical Ω j x).comp
      (fiberBlock (C.change i j x)) (fiberBlock (C.change i j x)) := by
  have he (v : V) :
      D E E (C.c j).symm (C.c j x) (0,fiberBlock (C.change i j x) v) =
      D E E (C.c i).symm (C.c i x) (0,v) := by
    have eq : (0, fiberBlock (C.change i j x) v) = C.change i j x (0,v) := by
      refine Prod.ext ?_ rfl
      rw [C.change_fst hf i j x hi hj]
      exact (map_zero _).symm
    rw [eq, C.change_apply i j x hi hj, C.reverse j x hj]
  ext v w
  change C.vertical Ω i x v w = C.vertical Ω j x
    (fiberBlock (C.change i j x) v) (fiberBlock (C.change i j x) w)
  rw [C.vertical_eval Ω i x hi, C.vertical_eval Ω j x hj, he, he]

def volume (i x : X) : ℝ := Real.sqrt (C.matrix Ω e i x).det
def jac (i x : X) : ℝ := (A.patch (C.idx i)).jac (f x) / C.volume Ω e i x

include hf nd in
theorem volume_pos (i x : X) (hi : x ∈ (C.c i).source) :
    0 < C.volume Ω e i x :=
  Real.sqrt_pos.mpr (C.det_pos hf Ω e nd i x hi)

include hf nd in
theorem jac_pos (i x : X) (hi : x ∈ (C.c i).source) :
    0 < C.jac Ω e i x :=
  div_pos ((A.patch _).positive _ (C.maps i x hi)) (C.volume_pos hf Ω e nd i x hi)

include hf in
theorem volume_change (i j x : X) (hi : x ∈ (C.c i).source) (hj : x ∈ (C.c j).source) :
    C.volume Ω e i x =
      |LinearMap.det (fiberBlock (C.change i j x))| * C.volume Ω e j x := by
  have hd : (C.matrix Ω e i x).det =
      LinearMap.det (fiberBlock (C.change i j x)) ^ 2 * (C.matrix Ω e j x).det := by
    rw [matrix, C.vertical_change hf Ω i j x hi hj, LinearMap.BilinForm.toMatrix_comp e e,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix, matrix]
    ring
  rw [volume, hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, volume]

variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]

include hf nd in
theorem jac_change
    (base : ∀ i j s, s ∈ (A.patch i).chart.source → s ∈ (A.patch j).chart.source →
      (A.patch j).jac s = (A.patch i).jac s *
        |(fderiv ℝ ((A.patch j).chart ∘ (A.patch i).chart.symm) ((A.patch i).chart s)).det|)
    (i j x : X) (hi : x ∈ (C.c i).source) (hj : x ∈ (C.c j).source) :
    C.jac Ω e j x = C.jac Ω e i x * |(C.change i j x).det| := by
  have hv := C.volume_change hf Ω e i j x hi hj
  have hp := (C.volume_pos hf Ω e nd i x hi).ne'
  have hq := (C.volume_pos hf Ω e nd j x hj).ne'
  have he : (A.patch (C.idx j)).jac (f x) =
      (A.patch (C.idx i)).jac (f x) * |(C.baseChange i j x).det| :=
    base _ _ _ (C.maps i x hi) (C.maps j x hj)
  rw [jac, jac, he, block_det _ _ (C.change_fst hf i j x hi hj), abs_mul]
  field_simp
  rw [hv]
  ring

include hf nd in
theorem jac_regular (hs : Subfibrations.SmoothTwo Ω) (hc : Subfibrations.ClosedTwo Ω)
    (hb : ∀ i, ContinuousOn (A.patch i).jac (A.patch i).chart.source)
    (i : X) : ContinuousOn (C.jac Ω e i) (C.c i).source := by
  have h := (smooth_closed_plot hs hc (C.c i).open_target (C.inverse i)).1.continuousOn
  have hm : ContinuousOn (C.matrix Ω e i) (C.c i).source := by
    simp_rw [funext (C.matrix_eq Ω e i)]
    exact (verticalMatrix (fun j => (fiberBasis B e j).val)).continuous.comp_continuousOn
      (h.comp (C.c i).continuousOn (fun _ ht => (C.c i).map_source ht))
  have hd : Continuous (Matrix.det : Matrix (Fin k) (Fin k) ℝ → ℝ) := continuous_id.matrix_det
  exact ((hb _).comp hf.continuous.continuousOn (C.maps i)).div
    (hd.comp_continuousOn hm).sqrt (fun x hx => (C.volume_pos hf Ω e nd i x hx).ne')

end Projecting
end NonlinearBKNMorphism.Graphs.GraphVolume
