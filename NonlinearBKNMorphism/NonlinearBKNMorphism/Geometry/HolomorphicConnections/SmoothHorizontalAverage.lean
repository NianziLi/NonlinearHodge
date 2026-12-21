import NonlinearBKNMorphism.Geometry.HolomorphicConnections.ProductFiberCoordinates

/-!
Li–Sheng, arXiv:2602.13838v3, §2, Proposition 2.24.
The local finiteness condition is expressed by finite sets of indices
valid throughout a neighborhood. Subordination gives a zero germ outside
each trivializing open set. The resulting finite sums are evaluated in
arbitrary smooth real charts, with the base tangent transformed by the
differential of the inverse base chart.
-/

noncomputable section
open Filter
open scoped Manifold ContDiff Topology BigOperators
open NzLean.DifferentialGeometry.Bundle214

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.HolomorphicConnections.ProductCoordinates

universe u

section FiniteCalculus

variable {ι : Type*} {E : Type*} {F : Type*}

lemma smooth_finite_sum [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (t : Finset ι) (q : ι → E → F) (x : E)
    (h : ∀ a, ContDiffAt ℝ ∞ (q a) x) :
    ContDiffAt ℝ ∞ (fun y => ∑ a ∈ t, q a y) x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact contDiffAt_const
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

lemma cMap_scale_add (r : ℝ) (L M : E →ₗ[ℝ] F) (z : CVec E) :
    cMap (r • L + M) z = (r : ℂ) • cMap L z + cMap M z := by
  apply vec_ext
  · change r • L (vr z) + M (vr z) =
      (r • L (vr z) - (0 : ℝ) • L (vi z)) + M (vr z)
    rw [zero_smul, sub_zero]
  · change r • L (vi z) + M (vi z) =
      (r • L (vi z) + (0 : ℝ) • L (vr z)) + M (vi z)
    rw [zero_smul, add_zero]

lemma cMap_weighted_sum (t : Finset ι) (r : ι → ℝ) (L : ι → E →ₗ[ℝ] F)
    (z : CVec E) :
    cMap (∑ a ∈ t, r a • L a) z = ∑ a ∈ t, (r a : ℂ) • cMap (L a) z := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply vec_ext <;> rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, cMap_scale_add, ih]

end FiniteCalculus

variable {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (B × V) X]
    {S : Type*} [TopologicalSpace S] [ChartedSpace B S]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace V Y]
    {f : X → S} {G : NzLean.DifferentialGeometry.Bundle214.ComplexFiberBundle
      (B := B) (V := V) (Y := Y) f} {ι : Type*}

/-- A locally finite smooth partition of unity subordinate to the chosen atlas.
The neighborhood formulation of subordination says that the closed support
of each weight lies in its corresponding open set. -/
structure Partition (A : Atlas G ι) where
  weight : ι → S → ℝ
  nonnegative : ∀ a s, 0 ≤ weight a s
  smooth : ∀ a, ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ (weight a)
  subordinate : ∀ a s, s ∉ A.U a → ∀ᶠ t in 𝓝 s, weight a t = 0
  local_sum : ∀ s : S, ∃ t : Finset ι, ∀ᶠ r in 𝓝 s,
    (∀ a, a ∉ t → weight a r = 0) ∧ (∑ a ∈ t, weight a r) = 1

/-- The coordinate expression of a real lift. -/
def display (f : X → S) (c : OpenPartialHomeomorph X (B × V))
    (b : OpenPartialHomeomorph S B) (L : (x : X) → B →ₗ[ℝ] RealT B V x)
    (p : (B × V) × B) : B × V :=
  let x := c.symm p.1
  dr (B × V) (B × V) c x (L x (dr B B b.symm (b (f x)) p.2))

/-- Smoothness of the bundle map in real charts on the total space and
base. The two real components encode the complexified tangent in CVec. -/
def SmoothInCharts (f : X → S)
    (L : (x : X) → CVec B →ₗ[ℂ] CVec (RealT B V x)) : Prop :=
  ∀ (c : OpenPartialHomeomorph X (B × V)) (b : OpenPartialHomeomorph S B),
    ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c c.source →
    ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c.symm c.target →
    ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ b b.source →
    ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ b.symm b.target →
    ∀ z ∈ c.target, f (c.symm z) ∈ b.source → ∀ d : B × B,
      ContDiffAt ℝ ∞ (fun p : (B × V) × (B × B) =>
        let x := c.symm p.1
        let v := cMap (dr B B b.symm (b (f x))) (vec p.2.1 p.2.2)
        let w := L x v
        let T := dr (B × V) (B × V) c x
        (T (vr w), T (vi w))) (z,d)

namespace Atlas

variable (A : Atlas G ι) [IsManifold 𝓘(ℝ,B) ∞ S]

lemma horizontal_smooth (a : ι) (c : OpenPartialHomeomorph X (B × V))
    (b : OpenPartialHomeomorph S B)
    (hc : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c c.source)
    (hci : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c.symm c.target)
    (hb : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ b b.source)
    (hbi : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ b.symm b.target)
    {z : B × V} (hz : z ∈ c.target) (hs : f (c.symm z) ∈ b.source)
    (ha : f (c.symm z) ∈ A.U a) (d : B) :
    ContDiffAt ℝ ∞ (display f c b (A.horizontal a)) (z,d) := by
  let x := c.symm z
  let s := f x
  let i := (A.e a x).2
  let v := fiberCoordinate V (A.e a) i x
  let t := b s
  have hi : (A.e a x).2 ∈ (chartAt V i).source := mem_chart_source V i
  have hv : v ∈ (chartAt V i).target := (chartAt V i).map_source hi
  have he : b.symm t = f x := b.left_inv hs
  have hta : b.symm t ∈ A.U a := by rw [he]; exact ha
  have hpt : fiberPoint V (A.e a) i (b.symm t) v = x := by
    rw [he]
    exact A.point_back a i ha hi
  have hX := hci.contMDiffAt (c.open_target.mem_nhds hz)
  have hS := (G.smooth x).comp z hX
  have hB := hb.contMDiffAt (b.open_source.mem_nhds hs)
  have hK := hbi.contMDiffAt (b.open_target.mem_nhds (b.map_source hs))
  have hQ : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c
      (fiberPoint V (A.e a) i (b.symm t) v) := by
    rw [hpt]
    exact hc.contMDiffAt (c.open_source.mem_nhds (c.map_target hz))
  let R : B × V → B × V := fun p => c (fiberPoint V (A.e a) i (b.symm p.1) p.2)
  have hR : ContDiffAt ℝ ∞ R (t,v) := A.smooth_read a i hK hta hv hQ
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ R) (t,v) := hR.fderiv_right (by simp)
  have h₁ : ContDiffAt ℝ ∞ (fun w : B × V => b (f (c.symm w))) z :=
    contMDiffAt_iff_contDiffAt.mp (hB.comp z hS)
  have h₂ : ContDiffAt ℝ ∞ (fun w : B × V => fiberCoordinate V (A.e a) i (c.symm w)) z :=
    contMDiffAt_iff_contDiffAt.mp ((A.smooth_coord a i ha hi).comp z hX)
  have h₃ : ContDiffAt ℝ ∞ (fun w : (B × V) × B =>
      (b (f (c.symm w.1)),fiberCoordinate V (A.e a) i (c.symm w.1))) (z,d) :=
    (h₁.prodMk h₂).comp (z,d) contDiff_fst.contDiffAt
  have h₄ : ContDiffAt ℝ ∞ (fun w : (B × V) × B => (w.2,(0 : V))) (z,d) :=
    contDiff_snd.contDiffAt.prodMk contDiffAt_const
  have h := (hD.comp (z,d) h₃).clm_apply h₄
  have hf : ContinuousAt (fun p : (B × V) × B => p.1) (z,d) :=
    continuous_fst.continuousAt
  have hsf : ContinuousAt (fun p : (B × V) × B => f (c.symm p.1)) (z,d) := by
    have hcomp := hS.continuousAt.comp hf
    exact hcomp
  have hyf : ContinuousAt (fun p : (B × V) × B => (A.e a (c.symm p.1)).2) (z,d) := by
    have hcoord := ((A.e a).continuousAt (A.mem_source a ha)).snd.comp hX.continuousAt
    have hcomp := hcoord.comp hf
    exact hcomp
  apply h.congr_of_eventuallyEq
  filter_upwards [enters hf c.open_target hz, enters hsf b.open_source hs,
    enters hsf (A.chart_spec a).open_base ha, enters hyf (chartAt V i).open_source hi]
    with w hwc hwb hwa hwy
  exact A.chart_derivative a i hwa hwy
    (hc.contMDiffAt (c.open_source.mem_nhds (c.map_target hwc)))
    (hbi.contMDiffAt (b.open_target.mem_nhds (b.map_source hwb)))
    (b.left_inv hwb) w.2

end Atlas

namespace Partition

variable {A : Atlas G ι} (P : Partition A)

/-- Precisely the nonzero weights at s. This makes all sums independent
of the particular local finite set witnessing local finiteness. -/
def active (s : S) : Finset ι := by
  classical
  exact (P.local_sum s).choose.filter (fun a => P.weight a s ≠ 0)

lemma mem_active (s : S) (a : ι) : a ∈ P.active s ↔ P.weight a s ≠ 0 := by
  classical
  unfold active
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_,h⟩
    by_contra hn
    exact h ((P.local_sum s).choose_spec.self_of_nhds.1 a hn)

lemma inactive {s : S} {a : ι} (h : a ∉ P.active s) : P.weight a s = 0 := by
  by_contra hn
  exact h ((P.mem_active s a).mpr hn)

lemma in_domain {s : S} {a : ι} (h : a ∈ P.active s) : s ∈ A.U a := by
  by_contra hn
  exact (P.mem_active s a).mp h ((P.subordinate a s hn).self_of_nhds)

lemma locally_finite (s : S) : ∃ t : Finset ι, ∀ᶠ r in 𝓝 s, P.active r ⊆ t := by
  obtain ⟨t,ht⟩ := P.local_sum s
  refine ⟨t,ht.mono ?_⟩
  intro r hr a ha
  by_contra hn
  exact (P.mem_active r a).mp ha (hr.1 a hn)

lemma sum_one (s : S) : (∑ a ∈ P.active s, P.weight a s) = 1 := by
  obtain ⟨t,ht⟩ := P.local_sum s
  obtain ⟨h₀,h₁⟩ := ht.self_of_nhds
  rw [← h₁]
  apply Finset.sum_subset
  · intro a ha
    by_contra hn
    exact (P.mem_active s a).mp ha (h₀ a hn)
  · intro a _ ha
    exact P.inactive ha

/-- Average of the real product lifts before complexification. -/
def mean (x : X) : B →ₗ[ℝ] RealT B V x :=
  ∑ a ∈ P.active (f x), P.weight a (f x) • A.horizontal a x

/-- Complex-linear extension in the project's real-pair convention. -/
def lift (x : X) : CVec B →ₗ[ℂ] CVec (RealT B V x) where
  toFun z := cMap (P.mean x) z
  map_add' := by
    intro z w
    apply vec_ext
    · exact map_add (P.mean x) (vr z) (vr w)
    · exact map_add (P.mean x) (vi z) (vi w)
  map_smul' := by
    intro r z
    apply vec_ext
    · change P.mean x (r.re • vr z - r.im • vi z) =
        r.re • P.mean x (vr z) - r.im • P.mean x (vi z)
      rw [map_sub, map_smul, map_smul]
    · change P.mean x (r.re • vi z + r.im • vr z) =
        r.re • P.mean x (vi z) + r.im • P.mean x (vr z)
      rw [map_add, map_smul, map_smul]

lemma lift_sum (x : X) (D : CVec B) :
    P.lift x D = ∑ a ∈ P.active (f x),
      (P.weight a (f x) : ℂ) • cMap (A.horizontal a x) D :=
  cMap_weighted_sum (P.active (f x)) (fun a => P.weight a (f x))
    (fun a => A.horizontal a x) D

lemma zero_near (a : ι) (x : X) (ha : f x ∉ A.U a) :
    ∀ᶠ y in 𝓝 x, ∀ D : CVec B,
      (P.weight a (f y) : ℂ) • cMap (A.horizontal a y) D = 0 := by
  have h := pull_near (G.smooth x).continuousAt (P.subordinate a (f x) ha)
  filter_upwards [h] with y hy
  intro D
  rw [hy, Complex.ofReal_zero, zero_smul]

lemma eval_sum {F : Type*} [AddCommGroup F] [Module ℝ F] (x : X)
    (q : RealT B V x →ₗ[ℝ] F) (v : B) (t : Finset ι) (ht : P.active (f x) ⊆ t) :
    q (P.mean x v) = ∑ a ∈ t, P.weight a (f x) • q (A.horizontal a x v) := by
  unfold mean
  rw [LinearMap.sum_apply, map_sum]
  calc
    _ = ∑ a ∈ P.active (f x), P.weight a (f x) • q (A.horizontal a x v) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [LinearMap.smul_apply, map_smul]
    _ = _ := by
      apply Finset.sum_subset ht
      intro a _ ha
      rw [P.inactive ha, zero_smul]

variable [IsManifold 𝓘(ℝ,B) ∞ S]

lemma mean_proj (x : X) (v : B) : proj G x (P.mean x v) = v := by
  have ht : P.active (f x) ⊆ P.active (f x) := by intro a ha; exact ha
  rw [P.eval_sum x (proj G x) v (P.active (f x)) ht]
  calc
    _ = ∑ a ∈ P.active (f x), P.weight a (f x) • v := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [A.horizontal_proj a (P.in_domain ha)]
    _ = v := by rw [← Finset.sum_smul, P.sum_one, one_smul]

lemma splitting (x : X) (D : CVec B) : cMap (proj G x) (P.lift x D) = D := by
  apply vec_ext
  · exact P.mean_proj x (vr D)
  · exact P.mean_proj x (vi D)

lemma smooth_mean (c : OpenPartialHomeomorph X (B × V))
    (b : OpenPartialHomeomorph S B)
    (hc : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c c.source)
    (hci : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c.symm c.target)
    (hb : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ b b.source)
    (hbi : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ b.symm b.target)
    {z : B × V} (hz : z ∈ c.target) (hs : f (c.symm z) ∈ b.source) (d : B) :
    ContDiffAt ℝ ∞ (display f c b P.mean) (z,d) := by
  let H : ι → (B × V) × B → B × V := fun a w =>
    P.weight a (f (c.symm w.1)) • display f c b (A.horizontal a) w
  have hx := hci.contMDiffAt (c.open_target.mem_nhds hz)
  have hF := (G.smooth (c.symm z)).comp z hx
  have hsf : ContinuousAt (fun w : (B × V) × B => f (c.symm w.1)) (z,d) := by
    have hf : ContinuousAt (fun w : (B × V) × B => w.1) (z,d) :=
      continuous_fst.continuousAt
    have hcomp := hF.continuousAt.comp hf
    exact hcomp
  have hH (a : ι) : ContDiffAt ℝ ∞ (H a) (z,d) := by
    by_cases ha : f (c.symm z) ∈ A.U a
    · have hw : ContDiffAt ℝ ∞ (fun w : B × V => P.weight a (f (c.symm w))) z :=
        contMDiffAt_iff_contDiffAt.mp ((P.smooth a (f (c.symm z))).comp z hF)
      exact (hw.comp (z,d) contDiff_fst.contDiffAt).smul
        (A.horizontal_smooth a c b hc hci hb hbi hz hs ha d)
    · have hzero : ContDiffAt ℝ ∞ (fun _ : (B × V) × B => (0 : B × V)) (z,d) :=
        contDiffAt_const
      apply hzero.congr_of_eventuallyEq
      filter_upwards [pull_near hsf (P.subordinate a (f (c.symm z)) ha)] with w hw
      change P.weight a (f (c.symm w.1)) • display f c b (A.horizontal a) w = 0
      rw [hw, zero_smul]
  obtain ⟨t,ht⟩ := P.locally_finite (f (c.symm z))
  apply (smooth_finite_sum t H (z,d) hH).congr_of_eventuallyEq
  filter_upwards [pull_near hsf ht] with w hw
  exact P.eval_sum (c.symm w.1) (dr (B × V) (B × V) c (c.symm w.1))
    (dr B B b.symm (b (f (c.symm w.1))) w.2) t hw

/-- Complexification has two real components, each given by the same
smooth real horizontal map. -/
theorem smooth_lift : SmoothInCharts f P.lift := by
  intro c b hc hci hb hbi z hz hs d
  have h₁ : ContDiffAt ℝ ∞ (fun w : (B × V) × (B × B) => w.1) (z,d) :=
    contDiff_fst.contDiffAt
  have h₂ : ContDiffAt ℝ ∞ (fun w : (B × V) × (B × B) => w.2) (z,d) :=
    contDiff_snd.contDiffAt
  have hr : ContDiffAt ℝ ∞ (fun w : (B × V) × (B × B) => (w.1,w.2.1)) (z,d) :=
    h₁.prodMk (contDiff_fst.contDiffAt.comp (z,d) h₂)
  have hi : ContDiffAt ℝ ∞ (fun w : (B × V) × (B × B) => (w.1,w.2.2)) (z,d) :=
    h₁.prodMk (contDiff_snd.contDiffAt.comp (z,d) h₂)
  change ContDiffAt ℝ ∞ (fun w : (B × V) × (B × B) =>
    (display f c b P.mean (w.1,w.2.1), display f c b P.mean (w.1,w.2.2))) (z,d)
  exact ((P.smooth_mean c b hc hci hb hbi hz hs d.1).comp (z,d) hr).prodMk
    ((P.smooth_mean c b hc hci hb hbi hz hs d.2).comp (z,d) hi)

end Partition
end ComplexFiberBundle.Geometry.HolomorphicConnections.ProductCoordinates
end
