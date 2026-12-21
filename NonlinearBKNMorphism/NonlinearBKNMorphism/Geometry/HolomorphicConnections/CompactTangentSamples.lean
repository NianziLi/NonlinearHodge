import NonlinearBKNMorphism.Geometry.AssociatedBundles.FiniteEvaluationsForVerticalFields
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith

noncomputable section

open Filter Set Metric
open scoped Classical Topology Manifold ContDiff
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields

namespace ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

/- Li–Sheng, Proposition 2.24. The finite-evaluation step in the local
normalization of a smooth family of fiber biholomorphisms. Fields and
coordinate samples are those already used for the direct image. -/

def change (a b : Y) (z : E) := chartAt E b ((chartAt E a).symm z)

lemma transform (A : ComplexAtlas E Y) {a b x : Y}
    (ha : x ∈ (chartAt E a).source) (hb : x ∈ (chartAt E b).source) (v : E) :
    fderiv ℂ (change a b) (chartAt E a x) (frame E a x v) = frame E b x v := by
  have hx := mem_chart_source E x
  have h₁ : DifferentiableAt ℂ (change x a) (origin E x) :=
    (A x a x hx ha).differentiableAt (by simp)
  have h₂ : DifferentiableAt ℂ (change a b) (change x a (origin E x)) := by
    rw [show change x a (origin E x) = chartAt E a x by unfold change; rw [back_origin]]
    exact (A a b x ha hb).differentiableAt (by simp)
  have e : change a b ∘ change x a =ᶠ[𝓝 (origin E x)] change x b := by
    filter_upwards [(back_limit E hx).eventually ((chartAt E a).open_source.eventually_mem ha)] with z hz
    simp only [Function.comp_apply, change, (chartAt E a).left_inv hz]
  have g := (h₂.hasFDerivAt.comp _ h₁.hasFDerivAt).congr_of_eventuallyEq e.symm
  have h := congrArg (fun L : E →L[ℂ] E => L v) g.fderiv
  change frame E b x v = fderiv ℂ (change a b) (change x a (origin E x)) (frame E a x v) at h
  rw [show change x a (origin E x) = chartAt E a x by unfold change; rw [back_origin]] at h
  exact h.symm

lemma transfer (A : ComplexAtlas E Y) {a b : Y} {z : E}
    (hz : z ∈ (chartAt E b).target) (ha : (chartAt E b).symm z ∈ (chartAt E a).source)
    (Z : Y → E) :
    atFrame E b z Z =
      fderiv ℂ (change a b) (change b a z) (atFrame E a (change b a z) Z) := by
  unfold change
  rw [atFrame_chart E _ _ ha]
  exact (transform A ha ((chartAt E b).map_target hz) _).symm

lemma allCharts (A : ComplexAtlas E Y) (Z : holFields E Y) {b : Y} {z : E}
    (hz : z ∈ (chartAt E b).target) :
    ContDiffAt ℂ ∞ (fun w => atFrame E b w Z.val) z := by
  let a := (chartAt E b).symm z
  have ha := mem_chart_source E a
  have hb : a ∈ (chartAt E b).source := (chartAt E b).map_target hz
  have eq : chartAt E b a = z := (chartAt E b).right_inv hz
  have h : ContDiffAt ℂ ∞ (change b a) z := eq ▸ A b a a hb ha
  have hh : ContDiffAt ℂ ∞ (fderiv ℂ (change a b)) (change b a z) :=
    (A a b a ha hb).fderiv_right (by simp)
  have hv : ContDiffAt ℂ ∞ (fun w => atFrame E a w Z.val) (change b a z) := Z.property a
  apply ((hh.comp z h).clm_apply (hv.comp z h)).congr_of_eventuallyEq
  have hy : ∀ᶠ w in 𝓝 z, (chartAt E b).symm w ∈ (chartAt E a).source :=
    ((chartAt E b).symm.continuousAt hz).tendsto.eventually ((chartAt E a).open_source.eventually_mem ha)
  filter_upwards [(chartAt E b).open_target.eventually_mem hz, hy] with w hw hwa
  exact transfer A hw hwa Z.val

structure Patches (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] where
  I : Finset Y
  K : Y → Set E
  compact : ∀ a, IsCompact (K a)
  inside : ∀ a, K a ⊆ (chartAt E a).target
  cover : ∀ x : Y, ∃ a ∈ I, x ∈ (chartAt E a).source ∧
    chartAt E a x ∈ interior (K a)

lemma patches_exist [FiniteDimensional ℂ E] [CompactSpace Y] :
    Nonempty (Patches E Y) := by
  let := FiniteDimensional.proper ℂ E
  have balls (a : Y) : ∃ r : ℝ, 0 < r ∧ closedBall (origin E a) r ⊆ (chartAt E a).target :=
    nhds_basis_closedBall.mem_iff.mp ((chartAt E a).open_target.mem_nhds
      ((chartAt E a).map_source (mem_chart_source E a)))
  choose r hr hr' using balls
  let K := fun a : Y => closedBall (origin E a) (r a)
  let U := fun a : Y => (chartAt E a).source ∩ (chartAt E a) ⁻¹' interior (K a)
  have o (a : Y) : IsOpen (U a) := (chartAt E a).isOpen_inter_preimage isOpen_interior
  have mem (a : Y) : a ∈ U a := by
    refine ⟨mem_chart_source E a, ?_⟩
    exact mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds (origin E a) (hr a))
  obtain ⟨I,hI⟩ := CompactSpace.elim_nhds_subcover U (fun a => (o a).mem_nhds (mem a))
  refine ⟨⟨I, K, fun a => isCompact_closedBall _ _,hr', fun x => ?_⟩⟩
  obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp (show x ∈ ⋃ a ∈ I, U a by rw [hI]; exact mem_univ x)
  exact ⟨a,ha,hx⟩

namespace Patches

variable (P : Patches E Y)

def Bound (Z : holFields E Y) (M : ℝ) : Prop :=
  ∀ a ∈ P.I, ∀ z ∈ P.K a, ‖atFrame E a z Z.val‖ ≤ M

lemma bound_exists (A : ComplexAtlas E Y) (Z : holFields E Y) :
    ∃ M : ℝ, 0 ≤ M ∧ P.Bound Z M ∧ ∀ c : ℝ, 0 ≤ c → P.Bound Z c → M ≤ c := by
  let vals := ⋃ a ∈ P.I, (fun z => ‖atFrame E a z Z.val‖) '' P.K a
  have h : BddAbove vals := by
    apply P.I.finite_toSet.bddAbove_biUnion.mpr
    intro a _
    exact (P.compact a).bddAbove_image fun z hz =>
      (allCharts A Z (P.inside a hz)).continuousAt.norm.continuousWithinAt
  have hb : BddAbove (insert 0 vals) := h.insert 0
  refine ⟨sSup (insert 0 vals), le_csSup hb (mem_insert _ _), ?_, ?_⟩
  · intro a ha z hz
    exact le_csSup hb (mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨a,ha,z,hz,rfl⟩))
  · intro c hc hZ
    apply csSup_le ⟨0,mem_insert _ _⟩
    intro v hv
    rcases hv with e | he
    · exact e ▸ hc
    · obtain ⟨a,ha,z,hz,rfl⟩ := mem_iUnion₂.mp he
      exact hZ a ha z hz

lemma localBound (A : ComplexAtlas E Y) (b : Y) (z : E) (hz : z ∈ (chartAt E b).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝 z, w ∈ (chartAt E b).target ∧
      ∀ Z : holFields E Y, ∀ M : ℝ, 0 ≤ M → P.Bound Z M → ‖atFrame E b w Z.val‖ ≤ C * M := by
  let x := (chartAt E b).symm z
  have hx : x ∈ (chartAt E b).source := (chartAt E b).map_target hz
  have eq : chartAt E b x = z := (chartAt E b).right_inv hz
  obtain ⟨a,ha,hx',hm⟩ := P.cover x
  let L := fun w : E => fderiv ℂ (change a b) (change b a w)
  have h : ContDiffAt ℂ ∞ (change b a) z := eq ▸ A b a x hx hx'
  have hh : ContDiffAt ℂ ∞ (fderiv ℂ (change a b)) (change b a z) :=
    (A a b x hx' hx).fderiv_right (by simp)
  have hL : ContinuousAt L z := (hh.comp z h).continuousAt
  refine ⟨‖L z‖+1,add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one,?_⟩
  have hl := hL.norm.eventually_lt (continuousAt_const (y := ‖L z‖+1)) (lt_add_one _)
  have hw : ∀ᶠ w in 𝓝 z, (chartAt E b).symm w ∈ (chartAt E a).source :=
    ((chartAt E b).symm.continuousAt hz).tendsto.eventually ((chartAt E a).open_source.eventually_mem hx')
  have hm' : ∀ᶠ w in 𝓝 z, change b a w ∈ P.K a := h.continuousAt (mem_interior_iff_mem_nhds.mp hm)
  filter_upwards [(chartAt E b).open_target.eventually_mem hz,hw,hm',hl] with w w₁ w₂ w₃ w₄
  refine ⟨w₁, ?_⟩
  intro Z M _ hZ
  rw [transfer A w₁ w₂]
  exact ((L w).le_opNorm _).trans (mul_le_mul w₄.le (hZ a ha _ w₃) (norm_nonneg _)
    (add_nonneg (norm_nonneg _) zero_le_one))

/-- One zero evaluation forces a strict contraction on a small ball.
The radius works simultaneously for all fields. -/
lemma contract (A : ComplexAtlas E Y) (b : Y) (z : E) (hz : z ∈ P.K b) :
    ∀ᶠ w in 𝓝 z, ∀ Z : holFields E Y, ∀ M : ℝ, 0 ≤ M → P.Bound Z M →
      Z.val ((chartAt E b).symm z) = 0 → ‖atFrame E b w Z.val‖ ≤ M / 2 := by
  obtain ⟨C,hC,h⟩ := P.localBound A b z (P.inside b hz)
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp h
  have hsmall : ∀ᶠ w in 𝓝 z, C / r * dist w z < 1/2 := by
    apply (continuousAt_const.mul (continuousAt_id.dist continuousAt_const)).eventually_lt
      continuousAt_const
    simp
  filter_upwards [ball_mem_nhds z hr,hsmall] with w hw hw'
  intro Z M hM hZ hzero
  let F := fun y => atFrame E b y Z.val
  have hF : DifferentiableOn ℂ F (ball z r) := fun y hy =>
    ((allCharts A Z (hr' (mem_ball.mp hy)).1).differentiableAt (by simp)).differentiableWithinAt
  have fz : F z = 0 := by
    change frame E b ((chartAt E b).symm z) (Z.val ((chartAt E b).symm z)) = 0
    rw [hzero, map_zero]
  have maps : MapsTo F (ball z r) (closedBall (F z) (C*M)) := by
    rw [fz]
    intro y hy
    rw [mem_closedBall, dist_zero_right]
    exact (hr' (mem_ball.mp hy)).2 Z M hM hZ
  have est := Complex.dist_le_div_mul_dist_of_mapsTo_ball hF maps hw
  rw [fz,dist_zero_right] at est
  refine est.trans ?_
  rw [mul_comm C M, mul_div_assoc, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hw'.le hM).trans_eq (by rw [← mul_div_assoc, mul_one])

lemma finiteContract (A : ComplexAtlas E Y) (b : Y) :
    ∃ D : Finset Y, ∀ Z : holFields E Y, ∀ M : ℝ, 0 ≤ M → P.Bound Z M →
      (∀ x ∈ D, Z.val x = 0) → ∀ w ∈ P.K b, ‖atFrame E b w Z.val‖ ≤ M / 2 := by
  let U := fun z : E => {w | ∀ Z : holFields E Y, ∀ M : ℝ, 0 ≤ M → P.Bound Z M →
    Z.val ((chartAt E b).symm z) = 0 → ‖atFrame E b w Z.val‖ ≤ M / 2}
  obtain ⟨D,_,cover⟩ := (P.compact b).elim_nhds_subcover U (P.contract A b)
  refine ⟨D.image (chartAt E b).symm, ?_⟩
  intro Z M hM hZ hzero w hw
  obtain ⟨z,hz,hw'⟩ := mem_iUnion₂.mp (cover hw)
  exact hw' Z M hM hZ (hzero _ (Finset.mem_image_of_mem _ hz))

include P in
lemma finiteZeros (A : ComplexAtlas E Y) :
    ∃ D : Finset Y, ∀ Z : holFields E Y, (∀ x ∈ D, Z.val x = 0) → Z = 0 := by
  choose D hd using P.finiteContract A
  refine ⟨P.I.biUnion D,?_⟩
  intro Z hzero
  obtain ⟨M,hM,hZ,hmin⟩ := P.bound_exists A Z
  have hsmall : P.Bound Z (M / 2) := by
    intro b hb
    exact hd b Z M hM hZ (fun x hx => hzero x (Finset.mem_biUnion.mpr ⟨b,hb,hx⟩))
  have hm := hmin (M / 2) (div_nonneg hM (by norm_num)) hsmall
  have he : M = 0 := by linarith
  apply Subtype.ext
  funext x
  change Z.val x = 0
  rw [← atFrame_origin E x Z.val]
  have hx : origin E x ∈ (chartAt E x).target := (chartAt E x).map_source (mem_chart_source E x)
  obtain ⟨C,_,hc⟩ := P.localBound A x (origin E x) hx
  have h := hc.self_of_nhds.2 Z M hM hZ
  rw [he,mul_zero] at h
  exact norm_le_zero_iff.mp h

end Patches

/-- Compactness gives finite-dimensionality without assuming a dimension
bound for the automorphism algebra, and actual pointwise cotangent samples. -/
theorem finiteHolomorphicTangent [FiniteDimensional ℂ E] [CompactSpace Y]
    (A : ComplexAtlas E Y) :
    FiniteDimensional ℂ (holFields E Y) ∧ Nonempty (Samples E Y) := by
  obtain ⟨P⟩ := patches_exist (E := E) (Y := Y)
  obtain ⟨D,hD⟩ := P.finiteZeros A
  let L : ↥(holFields E Y) →ₗ[ℂ] (D → E) :=
    LinearMap.pi fun x => (LinearMap.proj x.val).comp (holFields E Y).subtype
  have inj : Function.Injective L := by
    intro Z W h
    apply sub_eq_zero.mp
    refine hD (Z-W) (fun x hx => ?_)
    exact sub_eq_zero.mpr (congrFun h ⟨x,hx⟩)
  have fin := FiniteDimensional.of_injective L inj
  exact ⟨fin,samples_exist E Y⟩

end ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent
