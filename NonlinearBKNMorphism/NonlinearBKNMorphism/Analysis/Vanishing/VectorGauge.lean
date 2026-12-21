import NonlinearBKNMorphism.Analysis.Vanishing.VectorChernVanishing
import NonlinearBKNMorphism.Analysis.Vanishing.VectorLinearEnergy
import NonlinearBKNMorphism.Analysis.Vanishing.ChartPrimitive

/-!
# The global current of a smooth vector-bundle section

A holomorphic change of frame is specified by its action on the
coordinates of sections. Fiber norms determine the Gram matrices.
Differentiation of the induced unitary transformation gives compatibility
of the Chern derivatives and hence of the real one-form Im⟨u,Du⟩.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Filter Topology Complex ChernLu Chern Bochner Coupling.Global
open scoped RealInnerProductSpace Manifold ContDiff

variable {E W S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [TopologicalSpace S]
    {V : S → Type*} [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    {n : ℕ} [ChartedSpace E S]

local instance gaugeReal (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

local notation "c" => chartAt E
local notation "o" => (fun p : S => chartAt E p p)

variable (R : ∀ p : S, ChernFrame W V n (chartAt E p)) (u : ∀ s, V s)

/-- Transition in base coordinates from the chart at p to the chart at q. -/
def transfer (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [ChartedSpace E S]
    (p q : S) (x : E) : E := chartAt E q ((chartAt E p).symm x)

/-- Smooth metric and connection data together with holomorphic changes
of frame for the actual fibers. No covariant derivatives occur in the
change-of-frame law. -/
structure HolomorphicFrames : Prop where
  matrix : ∀ p y, y ∈ (c p).target → ContDiffAt ℝ ∞ (realMatrix (R p).J) y
  form : ∀ p y, y ∈ (c p).target → ContDiffAt ℝ ∞ (R p).A y
  overlap : ∀ p q, p ∈ (c q).source →
    ∃ H : E → W ≃L[ℂ] W, ∀ᶠ y in 𝓝 (o p),
      DifferentiableAt ℂ (fun z => (H z).toContinuousLinearMap) y ∧
      ∀ a : ∀ s, V s, (R q).coeff a (transfer E p q y) = H y ((R p).coeff a y)

/-- Smoothness in holomorphic coordinates with no assumption of holomorphicity. -/
def SmoothSection : Prop := ∀ p y, y ∈ (c p).target → ContDiffAt ℝ ∞ ((R p).coeff u) y

/-- Centered covector of the section. -/
def sectionCurrent (p : S) : E →L[ℝ] ℝ :=
  current (R p).A ((R p).unitary u) (o p)

variable {R u}
variable (hR : HolomorphicFrames R) (hu : SmoothSection R u)

include hR hu in
theorem smooth_unitary {p : S} {y : E} (hy : y ∈ (c p).target) :
    ContDiffAt ℝ ∞ ((R p).unitary u) y :=
  (hR.matrix p y hy).clm_apply (hu p y hy)

include hR hu in
theorem smooth_current {p : S} {y : E} (hy : y ∈ (c p).target) :
    ContDiffAt ℝ ∞ (current (R p).A ((R p).unitary u)) y := by
  have hf := smooth_unitary hR hu hy
  let ev : W →L[ℝ] (W →L[ℝ] W) →L[ℝ] W := ContinuousLinearMap.apply ℝ W
  have hev := ((ev.contDiff (n := ∞)).contDiffAt.comp y hf).clm_comp (hR.form p y hy)
  have hd : ContDiffAt ℝ ∞ (differential (R p).A ((R p).unitary u)) y :=
    (hf.fderiv_right (m := ∞) (by simp)).add hev
  exact ((innerSL ℝ (E := W)).contDiff.contDiffAt.comp y (hf.const_smul I)).clm_comp hd

private theorem gram_equal (p q : S) (H : E → W ≃L[ℂ] W) (y : E)
    (hy : y ∈ (c p).target) (hq : (c p).symm y ∈ (c q).source)
    (he : ∀ a : ∀ s, V s, (R q).coeff a (transfer E p q y) = H y ((R p).coeff a y)) :
    gram (R p).J y = gram (compareFrame (R q).J H (transfer E p q)) y := by
  classical
  let K := compareFrame (R q).J H (transfer E p q)
  have hn (z : W) : ‖(R p).J y z‖ = ‖K y z‖ := by
    let a : ∀ s, V s := Function.update 0 ((c p).symm y) ((R p).frame y z)
    have ha : (R p).coeff a y = z := by simp [ChernFrame.coeff,a]
    rw [← ha]
    change ‖(R p).unitary a y‖ = ‖(R q).J (transfer E p q y) (H y ((R p).coeff a y))‖
    rw [← he a,← (R p).norm_eq a hy]
    change _ = ‖(R q).unitary a (transfer E p q y)‖
    rw [transfer, ← (R q).norm_eq a ((c q).map_source hq),(c q).left_inv hq]
  funext a b
  change inner ℂ ((R p).J y a) ((R p).J y b) = inner ℂ (K y a) (K y b)
  rw [inner_eq_sum_norm_sq_div_four,inner_eq_sum_norm_sq_div_four]
  simp only [← map_smul,← map_add,← map_sub,hn]

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] [CompleteSpace W]

local instance : IsManifold 𝓘(ℝ,E) ∞ S := Graphs.realBaseSmooth E S

set_option maxHeartbeats 1100000 in
include hR hu in
theorem change_frame (p q : S) (hp : p ∈ (c q).source) :
    ∃ U : W ≃ₗᵢ[ℂ] W, (R q).unitary u (c q p) = U ((R p).unitary u (o p)) ∧
      ∀ v, differential (R q).A ((R q).unitary u) (c q p) (D E E (c q) p v) =
        U (differential (R p).A ((R p).unitary u) (o p) v) := by
  let x := o p
  let P := transfer E p q
  have h : p ∈ (c p).source := mem_chart_source _ _
  have hx : x ∈ (c p).target := (c p).map_source h
  have he : P x = c q p := by simp only [P,x,transfer,(c p).left_inv h]
  have hq : P x ∈ (c q).target := by rw [he]; exact (c q).map_source hp
  have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) 1 (c p).symm x :=
    contMDiffOn_chart_symm.contMDiffAt ((c p).open_target.mem_nhds hx)
  have hd : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) 1 (c q) ((c p).symm x) := by
    rw [(c p).left_inv h]
    exact contMDiffOn_chart.contMDiffAt ((c q).open_source.mem_nhds hp)
  have hP : DifferentiableAt ℂ P x := (hd.comp x hc).contDiffAt.differentiableAt one_ne_zero
  have ht : fderiv ℝ P x = D E E (c q) p :=
    Subfibrations.deriv_inChart (((contMDiffOn_chart (I := 𝓘(ℝ,E)) (n := ∞)).contMDiffAt
      ((c q).open_source.mem_nhds hp)).mdifferentiableAt (by simp))
  obtain ⟨H,hH⟩ := hR.overlap p q hp
  let K := compareFrame (R q).J H P
  have hg : gram (R p).J =ᶠ[𝓝 x] gram K := by
    have hs : (c p).symm x ∈ (c q).source := by rw [(c p).left_inv h]; exact hp
    filter_upwards [hH,(c p).open_target.mem_nhds hx,
      hc.continuousAt.preimage_mem_nhds ((c q).open_source.mem_nhds hs)] with y hy hy₁ hy₂
    exact gram_equal p q H y hy₁ hy₂ hy.2
  have hJ := (R p).chern x hx
  have hK := ((R q).chern _ hq).pull (H := H) hP hH.self_of_nhds.1
  let L := unitaryMatrix (R p).J K
  let T := unitary (R p).J K
  have hm : (R q).unitary u ∘ P =ᶠ[𝓝 x] fun y => L y ((R p).unitary u y) := by
    filter_upwards [hH,hg] with y hy hy'
    change (R q).J _ ((R q).coeff u (P y)) = T y ((R p).J y ((R p).coeff u y))
    rw [unitary_column hy',hy.2 u]
    rfl
  rw [← he,← ht]
  refine ⟨T x,hm.self_of_nhds,?_⟩
  intro v
  have h₁ := (smooth_unitary hR hu hx).differentiableAt (by simp)
  have h₂ := (smooth_unitary hR hu hq).differentiableAt (by simp)
  have h₃ := (unitary_diff hJ hK hg).hasFDerivAt.clm_apply h₁.hasFDerivAt
  have hv := DFunLike.congr_fun (h₃.congr_of_eventuallyEq hm).fderiv v
  rw [fderiv_comp x h₂ (hP.restrictScalars ℝ)] at hv
  have hdv : fderiv ℝ ((R q).unitary u) (P x) (fderiv ℝ P x v) =
      T x (fderiv ℝ ((R p).unitary u) x v) + fderiv ℝ L x v ((R p).unitary u x) := hv
  have hu₀ : (R q).unitary u (P x) = T x ((R p).unitary u x) := hm.self_of_nhds
  simp only [differential,_root_.add_apply,ContinuousLinearMap.flip_apply,hdv,hu₀,map_add,add_assoc]
  exact congrArg (_ + ·) (Chern.change hJ hK hg v ((R p).unitary u x))

include hR hu in
theorem current_change (p q : S) (hp : p ∈ (c q).source) (v : E) :
    sectionCurrent R u p v = current (R q).A ((R q).unitary u) (c q p) (D E E (c q) p v) := by
  obtain ⟨U,h₀,h₁⟩ := change_frame hR hu p q hp
  change ⟪I • (R p).unitary u (o p),differential (R p).A ((R p).unitary u) (o p) v⟫ =
    ⟪I • (R q).unitary u (c q p),differential (R q).A ((R q).unitary u) (c q p) _⟫
  rw [h₀,h₁,← U.map_smul,real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,U.inner_map_map]

include hR hu in
theorem plotOne_current (q : S) :
    plotOne (sectionCurrent R u) (c q).symm =ᶠ[𝓝 (o q)]
      current (R q).A ((R q).unitary u) := by
  filter_upwards [(c q).open_target.mem_nhds ((c q).map_source (mem_chart_source E q))]
    with y hy
  have hs := (c q).map_target hy
  have he : c q ∘ (c q).symm =ᶠ[𝓝 y] id := by
    filter_upwards [(c q).open_target.mem_nhds hy] with z hz using (c q).right_inv hz
  have h₁ := (contMDiffOn_chart (I := 𝓘(ℝ,E)) (n := ∞) (x := q)).contMDiffAt
    ((c q).open_source.mem_nhds hs)
  have h₂ := (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (n := ∞) (x := q)).contMDiffAt
    ((c q).open_target.mem_nhds hy)
  have h₃ := mfderiv_comp y (h₁.mdifferentiableAt (by simp)) (h₂.mdifferentiableAt (by simp))
  rw [he.mfderiv_eq,mfderiv_id] at h₃
  apply ContinuousLinearMap.ext
  intro v
  have hd : D E E (c q) ((c q).symm y) (D E E (c q).symm y v) = v :=
    DFunLike.congr_fun h₃.symm v
  change sectionCurrent R u ((c q).symm y) (D E E (c q).symm y v) = _
  rw [current_change hR hu _ _ hs,(c q).right_inv hy,hd]

include hR hu in
theorem section_primitive :
    PrimitiveOf (sectionCurrent R u) (derivativeOne (sectionCurrent R u)) := by
  apply primitiveOf_center
  intro p
  have hy := (c p).map_source (mem_chart_source E p)
  exact (smooth_current hR hu hy).congr_of_eventuallyEq (plotOne_current hR hu p)

include hR hu in
theorem section_exterior (p : S) (v w : E) :
    val (derivativeOne (sectionCurrent R u)) p ![v,w] =
      dCurrent (R p).A ((R p).unitary u) (o p) v w := by
  have he := plotOne_current hR hu p
  have hd := (smooth_current hR hu ((c p).map_source (mem_chart_source E p))).differentiableAt
    (by simp)
  have h (a b : E) :
      fderiv ℝ (fun y => current (R p).A ((R p).unitary u) y b) (o p) a =
      fderiv ℝ (current (R p).A ((R p).unitary u)) (o p) a b := by
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const b (o p))).fderiv]
    simp
  rw [derivativeOne_apply _ p (hd.congr_of_eventuallyEq he), he.fderiv_eq,dCurrent,h,h]

end NonlinearBKNMorphism.Vanishing.Vector
