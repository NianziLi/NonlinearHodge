import ComplexFiberBundle.Geometry.Mabuchi.SmallAutomorphismsYieldGroupFlow
import ComplexFiberBundle.Geometry.Mabuchi.NormalizedMabuchiPullback

noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace Metric
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

local notation "Z" => Coord n

private theorem montelChartDiff {x : Y} {z : Z} {f : Y → ℂ}
    (hz : z ∈ (chartAt Z x).target)
    (hf : MDifferentiableAt 𝓘(ℂ, Z) 𝓘(ℂ, ℂ) f ((chartAt Z x).symm z)) :
    DifferentiableAt ℂ (f ∘ (chartAt Z x).symm) z := by
  have hs := (contMDiffOn_chart_symm (I := 𝓘(ℂ, Z)) (n := ∞) (x := x)).mdifferentiableOn
    (by simp)
  exact (hf.comp z (hs.mdifferentiableAt ((chartAt Z x).open_target.mem_nhds hz))).differentiableAt

/-- The Cauchy bound in a chart controls all members of the family
on one neighborhood of the chosen point. -/
private theorem montelEquicontinuous
    {V : Set Y} (hV : IsOpen V) {f : ℕ → Y → ℂ} {M : ℝ}
    (hf : ∀ m, ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ, Z) 𝓘(ℂ, ℂ) (f m) y ∧ ‖f m y‖ ≤ M)
    {x : Y} (hx : x ∈ V) : EquicontinuousAt f x := by
  let e := chartAt Z x
  let U := e.target ∩ e.symm ⁻¹' V
  have hU : IsOpen U := e.symm.isOpen_inter_preimage hV
  have hex : x ∈ e.source := mem_chart_source Z x
  have hxU : e x ∈ U := ⟨e.map_source hex, by simpa only [mem_preimage, e.left_inv hex]⟩
  obtain ⟨R,hR,hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hxU)
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hsub : ∀ z ∈ closedBall (e x) r, closedBall z r ⊆ U := by
    intro z hz w hw
    apply hB
    exact mem_closedBall.mpr ((dist_triangle w z (e x)).trans
      ((add_le_add (mem_closedBall.mp hw) (mem_closedBall.mp hz)).trans_eq (add_halves R)))
  let F (m : ℕ) := f m ∘ e.symm
  have hd (m : ℕ) (z : Z) (hz : z ∈ U) : DifferentiableAt ℂ (F m) z :=
    montelChartDiff (x := x) hz.1 (hf m _ hz.2).1
  have hM := (norm_nonneg _).trans (hf 0 x hx).2
  have hbound (m : ℕ) (z : Z) (hz : z ∈ closedBall (e x) r) :
      ‖fderiv ℂ (F m) z‖ ≤ M / r :=
    holomorphicInteriorFirstBound hU (fun w hw => (hd m w hw).differentiableWithinAt)
      hr hM (hsub z hz) (fun w hw => (hf m _ (hsub z hz hw).2).2)
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have he : ContinuousAt e x := e.continuousAt hex
  have ht : Tendsto (fun y => M / r * dist (e x) (e y)) (𝓝 x) (𝓝 0) := by
    simpa only [dist_self, mul_zero] using
      (tendsto_const_nhds (x := M / r)).mul ((tendsto_const_nhds (x := e x)).dist he.tendsto)
  filter_upwards [ht.eventually (gt_mem_nhds hε), e.eventually_left_inverse hex,
    he.tendsto.eventually (closedBall_mem_nhds (e x) hr)] with y hy hy' hyB
  intro m
  have hxy : dist (F m (e x)) (F m (e y)) ≤ M / r * dist (e x) (e y) := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall (e x) r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => hd m z (hsub z hz (mem_closedBall_self hr.le))) (hbound m)
      hyB (mem_closedBall_self hr.le)
  simpa only [F, Function.comp_apply, e.left_inv hex, hy'] using hxy.trans_lt hy

private theorem montelLimit {K : Set Y} {f : ℕ → Y → ℂ} {u : Y → ℂ}
    (hd : ∀ᶠ m in atTop, ∀ y ∈ K, MDifferentiableAt 𝓘(ℂ, Z) 𝓘(ℂ, ℂ) (f m) y)
    (hc : TendstoUniformlyOn f u atTop K) {x : Y} (hx : x ∈ interior K) :
    MDifferentiableAt 𝓘(ℂ, Z) 𝓘(ℂ, ℂ) u x := by
  let e := chartAt Z x
  let U := e.target ∩ e.symm ⁻¹' interior K
  have hU : IsOpen U := e.symm.isOpen_inter_preimage isOpen_interior
  have hex : x ∈ e.source := mem_chart_source Z x
  have hxU : e x ∈ U := ⟨e.map_source hex, by simpa only [mem_preimage, e.left_inv hex]⟩
  have hgu : DifferentiableOn ℂ (u ∘ e.symm) U := by
    apply differentiableOn_of_compactComplexLimits (f := fun m => f m ∘ e.symm) hU
    intro S _ hS
    refine ⟨?_, (hc.comp e.symm).mono (fun _ hz => (interior_subset : interior K ⊆ K) (hS hz).2)⟩
    filter_upwards [hd] with m hm
    intro z hz
    exact montelChartDiff (x := x) (hS hz).1 (hm _ ((interior_subset : interior K ⊆ K) (hS hz).2))
  have he := (contMDiffOn_chart (I := 𝓘(ℂ, Z)) (n := ∞) (x := x)).mdifferentiableOn
    (by simp)
  have he' : MDifferentiableAt 𝓘(ℂ, Z) 𝓘(ℂ, Z) e x :=
    he.mdifferentiableAt (e.open_source.mem_nhds hex)
  apply ((hgu.differentiableAt (hU.mem_nhds hxU)).mdifferentiableAt.comp x he').congr_of_eventuallyEq
  filter_upwards [e.eventually_left_inverse hex] with y hy
  simp only [Function.comp_apply, hy]

private theorem montelCompact {V K : Set Y} (hV : IsOpen V) (hK : IsCompact K)
    (sub : K ⊆ V) {f : ℕ → Y → ℂ} {M : ℝ}
    (h : ∀ᶠ m in atTop, ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ, Z) 𝓘(ℂ, ℂ) (f m) y ∧ ‖f m y‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : Y → ℂ, TendstoUniformlyOn (fun m => f (φ m)) u atTop K := by
  classical
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have htail (m : ℕ) := hN (N + m) (Nat.le_add_right N m)
  have hcont (m : ℕ) : Continuous (fun x : ↥K => f (N + m) x.val) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (htail m x (sub x.property)).1.continuousAt.comp continuous_subtype_val.continuousAt
  let b (m : ℕ) : BoundedContinuousFunction ↥K ℂ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x : ↥K => f (N + m) x.val, hcont m⟩
  let A := Set.range b
  have hequi : Equicontinuous ((↑) : ↥A → ↥K → ℂ) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have he := montelEquicontinuous (f := fun m => f (N + m)) hV htail (sub x.property)
    have ht : Tendsto (fun y : ↥K => y.val) (𝓝 x) (𝓝 x.val) :=
      continuous_subtype_val.continuousAt
    filter_upwards [ht.eventually (Metric.equicontinuousAt_iff_right.mp he ε hε)] with y hy
    rintro ⟨g, m, rfl⟩
    exact hy m
  have hc : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) M)
      (isCompact_closedBall _ _) A ?_ hequi
    intro g x hg
    obtain ⟨m, rfl⟩ := hg
    rw [mem_closedBall, dist_zero_right]
    exact (htail m x (sub x.property)).2
  have hbc (m : ℕ) : b m ∈ closure A := subset_closure (Set.mem_range_self m)
  obtain ⟨v, _, ψ, hψ, hv⟩ := hc.tendsto_subseq hbc
  let u (x : Y) := if hx : x ∈ K then v ⟨x, hx⟩ else 0
  refine ⟨fun m => N + ψ m, fun _ _ hij => Nat.add_lt_add_left (hψ hij) _, u, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hv ε hε] with m hm
  intro y hy
  have hd : dist (b (ψ m) ⟨y, hy⟩) (v ⟨y, hy⟩) ≤ dist (b (ψ m)) v :=
    BoundedContinuousFunction.dist_coe_le_dist (⟨y, hy⟩ : ↥K)
  have ht : dist (f (N + ψ m) y) (v ⟨y, hy⟩) < ε := hd.trans_lt hm
  simpa only [u, dite_eq_left hy, dist_comm] using ht

/-- A single subsequence converges uniformly on all compact pieces of a
finite family of open subsets. The limits are holomorphic on the interiors. -/
theorem finiteMontel {I : Type*} [Finite I] {V K : I → Set Y}
    (hV : ∀ i, IsOpen (V i)) (hK : ∀ i, IsCompact (K i)) (sub : ∀ i, K i ⊆ V i)
    {f : ℕ → I → Y → ℂ} {M : ℝ}
    (h : ∀ᶠ m in atTop, ∀ i, ∀ y ∈ V i,
      MDifferentiableAt 𝓘(ℂ, Z) 𝓘(ℂ, ℂ) (f m i) y ∧ ‖f m i y‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : I → Y → ℂ, ∀ i,
      TendstoUniformlyOn (fun m => f (φ m) i) (u i) atTop (K i) ∧
      ∀ y ∈ interior (K i), MDifferentiableAt 𝓘(ℂ, Z) 𝓘(ℂ, ℂ) (u i) y := by
  classical
  let := Fintype.ofFinite I
  have hex (s : Finset I) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s, ∃ v : Y → ℂ,
      TendstoUniformlyOn (fun m => f (φ m) i) v atTop (K i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, fun i hi => (Finset.notMem_empty i hi).elim⟩
    | @insert i s _ ih =>
      obtain ⟨φ, hφ, hold⟩ := ih
      obtain ⟨ψ, hψ, v, hlim⟩ := montelCompact
        (f := fun m => f (φ m) i) (M := M) (hV i) (hK i) (sub i)
        ((hφ.tendsto_atTop.eventually h).mono (fun _ hm => hm i))
      refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with hki | hks
      · subst k
        exact ⟨v, hlim⟩
      · obtain ⟨w, hconv⟩ := hold k hks
        refine ⟨w, ?_⟩
        rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
        intro ε hε
        exact hψ.tendsto_atTop.eventually (hconv ε hε)
  obtain ⟨φ, hφ, hall⟩ := hex Finset.univ
  choose u hu using fun i => hall i (Finset.mem_univ i)
  refine ⟨φ, hφ, u, fun i => ⟨hu i, ?_⟩⟩
  intro y hy
  apply montelLimit _ (hu i) hy
  filter_upwards [hφ.tendsto_atTop.eventually h] with m hm
  exact fun z hz => (hm i z (sub i hz)).1

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
