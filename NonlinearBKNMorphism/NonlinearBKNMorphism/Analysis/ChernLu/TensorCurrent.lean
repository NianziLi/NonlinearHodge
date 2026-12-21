import NonlinearBKNMorphism.Analysis.ChernLu.HermitianGreen
import NonlinearBKNMorphism.Analysis.Bochner.HermitianSections

/-!
# Green currents from first-order tensors

Write a and ∇a in unitary trivializations over the integration charts.
The transition law only compares section and derivative values in two
trivializations. It gives both local scalar one-forms and identifies
their dual vector fields with the intrinsic frame sums. The type sign
is a parameter common to the two calculations.
-/

noncomputable section

namespace NonlinearBKNMorphism.ChernLu

open Complex Filter MeasureTheory Bochner
open scoped Topology Manifold ContDiff

section Covectors
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]

local instance : InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W

private def rotate (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : E →L[ℝ] E :=
  (I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ

/-- The real one-form −Re⟨∇_{Jr}a − ki∇ᵣa,a⟩/4, k = ±1. -/
def pairingForm (k : ℝ) (a : W) (N : E →L[ℝ] W) : E →L[ℝ] ℝ :=
  (-(4:ℝ)⁻¹) • (innerSLFlip ℝ a).comp
    (N.comp (rotate E) - k • (rotate W).comp N)

theorem pairingForm_apply (k : ℝ) (a : W) (N : E →L[ℝ] W) (r : E) :
    pairingForm k a N r = -(4:ℝ)⁻¹ *
      ((inner ℂ (N (I • r)) a).re - k * (inner ℂ (I • N r) a).re) := by
  change -(4:ℝ)⁻¹ * inner ℝ (N (I • r) - k • I • N r) a = _
  rw [inner_sub_left, real_inner_smul_left, real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ]
  rfl

theorem pairingForm_smooth (k : ℝ) {a : E → W} {N : E → E →L[ℝ] W} {y : E}
    (ha : ContDiffAt ℝ 1 a y) (hN : ContDiffAt ℝ 1 N y) :
    ContDiffAt ℝ 1 (fun z => pairingForm k (a z) (N z)) y := by
  have h₁ := (innerSLFlip ℝ (E := W)).contDiff.contDiffAt.comp y ha
  have h₂ := hN.clm_comp (contDiffAt_const (c := rotate E))
  have h₃ := (contDiffAt_const (c := rotate W)).clm_comp hN
  exact (h₁.clm_comp (h₂.sub (h₃.const_smul k))).const_smul _

end Covectors

namespace Frame

variable {E M T V : Type*} {n : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup T] [NormedSpace ℂ T]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [TopologicalSpace M] [ChartedSpace E M]
  {B : M → Module.Basis (Fin n) ℂ E} {v : M → Fin n → V}
  (t : ∀ p, Frame B v p T)
  [MeasurableSpace E] [MeasurableSpace M]
  {μ : Measure M} {ν : Measure E} {A : VolumeAtlas μ ν}

local notation "F" => Columns (Fin n) V
local notation "center" => (fun p : M => chartAt E p p)

/-- Local tensor coordinates over a volume atlas. The unitary change of
fiber coordinates relates a and both real components of ∇a pointwise.
No derivatives of the change of frame are required. -/
structure TensorCharts (A : VolumeAtlas μ ν) where
  a : Fin A.count → E → F
  nabla : Fin A.count → E → E →L[ℝ] F
  smooth : ∀ i y, y ∈ (A.patch i).chart.target → ContDiffAt ℝ 1 (a i) y
  derivative : ∀ i y, y ∈ (A.patch i).chart.target → ContDiffAt ℝ 1 (nabla i) y
  change : ∀ i p, p ∈ (A.patch i).chart.source →
    let P := transition (A.patch i).chart p
    ∀ᶠ y in 𝓝 (center p), ∃ U : F ≃ₗᵢ[ℂ] F, a i (P y) = U ((t p).a y) ∧
      ∀ j, nabla i (P y) (fderiv ℝ P y (B p j)) = U ((t p).dx j (t p).a y) ∧
        nabla i (P y) (fderiv ℝ P y (I • B p j)) = U ((t p).dy j (t p).a y)

/-- The real unitary axes in the integration chart arise from the same
basis as the derivatives in the Bochner identity. -/
structure AdaptedAtlas (A : VolumeAtlas μ ν) (B : M → Module.Basis (Fin n) ℂ E)
    (r w : Fin A.count → M → Fin n → E) : Prop where
  smooth : ∀ i p, p ∈ (A.patch i).chart.source →
    ContDiffAt ℝ 2 (transition (A.patch i).chart p) (center p)
  complex : ∀ i p, p ∈ (A.patch i).chart.source →
    ∀ᶠ y in 𝓝 (center p), ∀ X : E,
      fderiv ℝ (transition (A.patch i).chart p) y (I • X) =
        I • fderiv ℝ (transition (A.patch i).chart p) y X
  frameX : ∀ i p, p ∈ (A.patch i).chart.source → ∀ j,
    fderiv ℝ (transition (A.patch i).chart p) (center p) (B p j) = r i p j
  frameY : ∀ i p, p ∈ (A.patch i).chart.source → ∀ j,
    fderiv ℝ (transition (A.patch i).chart p) (center p) (I • B p j) = w i p j

namespace TensorCharts

variable {t} (h : TensorCharts t A) {r w : Fin A.count → M → Fin n → E}

/-- Both first-order pairings use the same tensor representative. -/
def form (k : ℝ) (i : Fin A.count) (y : E) : E →L[ℝ] ℝ :=
  pairingForm k (h.a i y) (h.nabla i y)

theorem form_smooth (k : ℝ) (i : Fin A.count) (y : E) (hy : y ∈ (A.patch i).chart.target) :
    ContDiffAt ℝ 1 (h.form k i) y :=
  pairingForm_smooth k (h.smooth i y hy) (h.derivative i y hy)

theorem currentAt (ha : AdaptedAtlas A B r w) (k : ℝ) (i : Fin A.count) (p : M)
    (hp : p ∈ (A.patch i).chart.source) :
    CurrentAt t k (A.patch i).chart p (h.form k i) (r i p) (w i p) := by
  refine ⟨ha.smooth i p hp, ha.frameX i p hp, ha.frameY i p hp, ?_, ?_⟩
  · intro j
    filter_upwards [h.change i p hp, ha.complex i p hp] with y hy hi
    obtain ⟨U, hu, hd⟩ := hy
    simp only [Flux.pullComponent, form, pairingForm_apply, ← hi, hu,
      (hd j).1, (hd j).2, ← U.map_smul, U.inner_map_map,
      Pi.smul_apply, Flux.component, Flux.pair, Pi.add_apply, smul_eq_mul]
    simp only [real_inner_eq_re_inner ℂ, RCLike.re_to_complex]
    ring
  · intro j
    filter_upwards [h.change i p hp, ha.complex i p hp] with y hy hi
    obtain ⟨U, hu, hd⟩ := hy
    simp only [Flux.pullComponent, form, pairingForm_apply, ← hi, smul_smul, I_mul_I,
      neg_one_smul, map_neg, hu, (hd j).1, (hd j).2, ← U.map_smul,
      inner_neg_left, U.inner_map_map, Pi.smul_apply, Flux.component, Flux.pair,
      Pi.add_apply, smul_eq_mul]
    simp only [real_inner_eq_re_inner ℂ, RCLike.re_to_complex, neg_re]
    ring

end TensorCharts
/-- The dual tangent vector at p is a unitary-frame sum of the two
first-order pairings at p. It has no chart or partition index. -/
def fluxVector (k : ℝ) (p : M) : TangentSpace 𝓘(ℝ,E) p :=
  let s := t p
  let x := center p
  show E from ∑ j, (((4 : ℝ)⁻¹ * Flux.component k s.a (s.dx j s.a) (s.dy j s.a) x) • (B p j) -
    (-(4 : ℝ)⁻¹ * Flux.component (-k) s.a (s.dy j s.a) (s.dx j s.a) x) • (I • B p j))

private theorem mvfderiv_chart (i : Fin A.count) (p : M) (hp : p ∈ (A.patch i).chart.source)
    (X : TangentSpace 𝓘(ℝ,E) p) :
    mvfderiv 𝓘(ℝ,E) (A.patch i).chart p X =
      fderiv ℝ (transition (A.patch i).chart p) (center p) X := by
  classical
  rw [mvfderiv, mfderiv, ite_eq_left_iff.mpr (by
    intro h
    exact (h (A.chart_diff i p hp)).elim)]
  change fderivWithin ℝ (transition (A.patch i).chart p) (Set.range (id : E → E)) (center p) X = _
  rw [Set.range_id, fderivWithin_univ]

omit [MeasurableSpace E] [MeasurableSpace M] in
private theorem vector_chart {k : ℝ} {c : OpenPartialHomeomorph M E} {p : M}
    {α : E → E →L[ℝ] ℝ} {r w : Fin n → E}
    (h : CurrentAt t k c p α r w) :
    fderiv ℝ (transition c p) (center p) (fluxVector t k p) =
      ∑ j, ((α (c p) (w j)) • r j - (α (c p) (r j)) • w j) := by
  unfold fluxVector
  dsimp only
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hx := (h.x j).self_of_nhds
  have hy := (h.y j).self_of_nhds
  simp only [Flux.pullComponent, transition_center, h.frameX, h.frameY, Pi.smul_apply,
    smul_eq_mul] at hx hy
  rw [map_sub, map_smul, map_smul, h.frameX, h.frameY, hx, hy]

/-- A contraction with each coordinate covector proves the required
weighted vector identity on every chart. -/
theorem weighted_flux {k : ℝ} {α : Fin A.count → E → E →L[ℝ] ℝ}
    {r w : Fin A.count → M → Fin n → E} {D : Fin A.count → Fin A.dim → Fin A.dim → E → ℝ}
    (inverse : ∀ i p, p ∈ (A.patch i).chart.source → ∀ M : E →L[ℝ] E →L[ℝ] ℝ,
      (A.patch i).jac p * (∑ j, ∑ l, D i j l ((A.patch i).chart p) * M (A.basis j) (A.basis l)) =
        ∑ m, (M (r i p m) (w i p m) - M (w i p m) (r i p m)))
    (hc : ∀ i p, p ∈ (A.patch i).chart.source →
      CurrentAt t k (A.patch i).chart p (α i) (r i p) (w i p))
    [FiniteDimensional ℝ E] (i : Fin A.count) (j : Fin A.dim) (y : E)
    (hy : y ∈ (A.patch i).chart.target) :
    A.weighted (fluxVector t k) i j y = ∑ l, D i j l y * α i y (A.basis l) := by
  let c := (A.patch i).chart
  let p := c.symm y
  have hp : p ∈ c.source := c.map_target hy
  have hv := vector_chart t (hc i p hp)
  have hb := inverse i p hp ((A.basis.coord j).toContinuousLinearMap.smulRight (α i ((A.patch i).chart p)))
  have he : (A.patch i).chart p = y := c.right_inv hy
  rw [Finset.sum_eq_single j] at hb
  · simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, ite_true, one_mul, he] at hb
    have hd : (A.patch i).jac p ≠ 0 := ((A.patch i).positive p hp).ne'
    unfold VolumeAtlas.weighted VolumeAtlas.coordVector
    dsimp only
    rw [div_eq_iff hd, mul_comm _ ((A.patch i).jac p), mvfderiv_chart i p hp, hv]
    rw [← Module.Basis.coord_apply]
    simp only [map_sum, map_sub, map_smul, smul_eq_mul, he]
    rw [hb]
    exact Finset.sum_congr rfl fun m _ => by simp only [Module.Basis.coord_apply]; ring
  · intro r _ hr
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, hr]
  · simp

namespace TensorCharts

variable {t} (h : TensorCharts t A) [FiniteDimensional ℝ E]

/-- Both primitives used for balanced Green integration are obtained from
the same local section and its covariant derivative. -/
def primitive {g : Balanced A n} (ha : AdaptedAtlas A B g.v g.w) (k : ℝ) : Primitive g where
  α := h.form k
  smooth := h.form_smooth k
  V := fluxVector t k
  dual := weighted_flux t g.inverse (h.currentAt ha k)

def current {g : HermitianVolume A n} (ha : AdaptedAtlas A B g.v g.w)
    (hD : ∀ i j l y, y ∈ (A.patch i).chart.target → ContDiffAt ℝ 1 (g.D i j l) y)
    (k : ℝ) : HermitianCurrent g where
  α := h.form k
  smooth := h.form_smooth k
  vector := fluxVector t k
  dual := weighted_flux t g.inverse (h.currentAt ha k)
  regular i j y hy := by
    have he : A.weighted (fluxVector t k) i j =ᶠ[𝓝 y] fun z =>
        ∑ l, g.D i j l z * h.form k i z (A.basis l) := by
      filter_upwards [(A.patch i).chart.open_target.mem_nhds hy] with z hz
      exact weighted_flux t g.inverse (h.currentAt ha k) i j z hz
    refine ContDiffAt.congr_of_eventuallyEq ?_ he
    apply ContDiffAt.sum
    exact fun l _ => (hD i j l y hy).mul ((h.form_smooth k i y hy).clm_apply contDiffAt_const)

end TensorCharts

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 M]

local instance : IsManifold 𝓘(ℝ,E) ∞ M := Graphs.realBaseSmooth E M

/-- For a subatlas of the given holomorphic atlas all transition
regularity and complex linearity follow from the charts themselves. -/
theorem AdaptedAtlas.of_preferred {r w : Fin A.count → M → Fin n → E}
    (hc : ∀ i, ∃ p : M, (A.patch i).chart = chartAt E p)
    (hr : ∀ i p, p ∈ (A.patch i).chart.source → ∀ j,
      mvfderiv 𝓘(ℝ,E) (A.patch i).chart p (B p j) = r i p j)
    (hw : ∀ i p, p ∈ (A.patch i).chart.source → ∀ j,
      mvfderiv 𝓘(ℝ,E) (A.patch i).chart p (I • B p j) = w i p j) :
    AdaptedAtlas A B r w := by
  constructor
  · intro i p hp
    obtain ⟨q,hq⟩ := hc i
    rw [hq] at hp ⊢
    have h₁ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p).symm (chartAt E p p) :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt E p).open_target.mem_nhds
        ((chartAt E p).map_source (mem_chart_source _ _)))
    have h₂ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E q)
        ((chartAt E p).symm (chartAt E p p)) := by
      rw [(chartAt E p).left_inv (mem_chart_source _ _)]
      exact contMDiffOn_chart.contMDiffAt ((chartAt E q).open_source.mem_nhds hp)
    exact (h₂.comp _ h₁).contDiffAt.of_le (by simp)
  · intro i p hp
    obtain ⟨q,hq⟩ := hc i
    rw [hq] at hp ⊢
    have h₁ : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) 1 (chartAt E p).symm (chartAt E p p) :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt E p).open_target.mem_nhds
        ((chartAt E p).map_source (mem_chart_source _ _)))
    have h₂ : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) 1 (chartAt E q)
        ((chartAt E p).symm (chartAt E p p)) := by
      rw [(chartAt E p).left_inv (mem_chart_source _ _)]
      exact contMDiffOn_chart.contMDiffAt ((chartAt E q).open_source.mem_nhds hp)
    have hP : ContDiffAt ℂ 1 (transition (chartAt E q) p) (chartAt E p p) :=
      (h₂.comp _ h₁).contDiffAt
    filter_upwards [hP.eventually (by simp)] with y hy
    intro X
    rw [((hy.differentiableAt one_ne_zero).hasFDerivAt.restrictScalars ℝ).fderiv]
    exact map_smul (fderiv ℂ (transition (chartAt E q) p) y) I X
  · intro i p hp j
    exact (mvfderiv_chart i p hp (B p j)).symm.trans (hr i p hp j)
  · intro i p hp j
    exact (mvfderiv_chart i p hp (I • B p j)).symm.trans (hw i p hp j)

/-- A balanced atlas equipped with the inverse frame relations of §4
has the required forward frame relations as well. -/
theorem AdaptedAtlas.of_frameCharts {g : Balanced A n}
    (hc : ∀ i, ∃ p : M, (A.patch i).chart = chartAt E p)
    (fc : Graphs.Hamiltonian.FrameCharts g B) : AdaptedAtlas A B g.v g.w := by
  have h (i : Fin A.count) (p : M) (hp : p ∈ (A.patch i).chart.source) (X : E) :
      mvfderiv 𝓘(ℝ,E) (A.patch i).chart p
        (Coupling.Global.D E E (A.patch i).chart.symm ((A.patch i).chart p) X) = X := by
    let c := (A.patch i).chart
    have hy := c.map_source hp
    have e : c ∘ c.symm =ᶠ[𝓝 (c p)] id := by
      filter_upwards [c.open_target.mem_nhds hy] with z hz
      exact c.right_inv hz
    have h₁ : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) c (c.symm (c p)) := by
      rw [c.left_inv hp]
      exact A.chart_diff i p hp
    have h₂ := e.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
    rw [mfderiv_comp _ h₁ (A.inverse_diff i _ hy), mfderiv_id, c.left_inv hp] at h₂
    exact DFunLike.congr_fun h₂ X
  apply AdaptedAtlas.of_preferred hc
  · intro i p hp j
    rw [← fc.first i p hp]
    exact h i p hp _
  · intro i p hp j
    rw [← fc.second i p hp]
    exact h i p hp _

end Frame
end NonlinearBKNMorphism.ChernLu
