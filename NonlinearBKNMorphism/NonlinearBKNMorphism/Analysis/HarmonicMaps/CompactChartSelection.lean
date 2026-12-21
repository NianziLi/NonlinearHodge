import NonlinearBKNMorphism.Analysis.HarmonicMaps.FirstDerivativeLimits
import Mathlib.Geometry.Manifold.ChartedSpace

/-! Selection of a common target chart for a sequence converging on a dense
set. The first exit argument uses the differential bound only where the
coordinate expression is defined. -/

set_option maxHeartbeats 2700000

noncomputable section

open Filter Set Metric TopologicalSpace
open scoped Topology

namespace ComplexFiberBundle.Analysis.HarmonicMaps.LocalCompactness

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def chartRep (e : OpenPartialHomeomorph X E) (d : OpenPartialHomeomorph M F)
    (w : X → M) (z : E) : F := d (w (e.symm z))

theorem dense_subsequence [SecondCountableTopology X] [FirstCountableTopology M]
    (w : ℕ → X → M) (K : X → Set M) (hk : ∀ x, IsCompact (K x))
    (hm : ∀ n x, w n x ∈ K x) :
    ∃ (D : Set X) (σ : ℕ → ℕ), Dense D ∧ StrictMono σ ∧
      ∀ x ∈ D, ∃ y : M, Tendsto (fun n => w (σ n) x) atTop (𝓝 y) := by
  classical
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense X
  letI : Countable D := hD.to_subtype
  letI : ∀ x : D, CompactSpace ↥(K x) :=
    fun x => isCompact_iff_compactSpace.mp (hk x)
  let u (n : ℕ) (x : D) : ↥(K x) := ⟨w n x, hm n x⟩
  obtain ⟨l, σ, hσ, hl⟩ := CompactSpace.tendsto_subseq u
  refine ⟨D, σ, hd, hσ, ?_⟩
  intro x hx
  let y : D := ⟨x, hx⟩
  refine ⟨(l y).val, ?_⟩
  exact continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hl y)

private theorem dense_chart {D : Set X} (hd : Dense D) (e : OpenPartialHomeomorph X E)
    {z : E} (hz : z ∈ e.target) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ e.target, dist y z < r ∧ e.symm y ∈ D := by
  have hs := e.map_target hz
  have hb : ball z r ∈ 𝓝 (e (e.symm z)) := by
    rw [e.right_inv hz]
    exact ball_mem_nhds _ hr
  have hf : ∃ᶠ x in 𝓝 (e.symm z), x ∈ D :=
    mem_closure_iff_frequently.mp (hd _)
  by_contra hn
  apply hf
  filter_upwards [e.open_source.mem_nhds hs,
    (e.continuousAt hs).preimage_mem_nhds hb] with x hx hx'
  intro hD
  exact hn ⟨e x, e.map_source hx, mem_ball.mp hx', by rwa [e.left_inv hx]⟩

private def window (d : OpenPartialHomeomorph M F) (b : F) (r : ℝ) : Set M :=
  {y | y ∈ d.source ∧ dist (d y) b ≤ r}

private theorem window_mem {d : OpenPartialHomeomorph M F} {b : F} {r : ℝ} {y : M}
    (hy : y ∈ d.source) (hr : dist (d y) b < r) : window d b r ∈ 𝓝 y := by
  have h := (d.continuousAt hy).preimage_mem_nhds
    (isOpen_ball.mem_nhds (show d y ∈ ball b r from mem_ball.mpr hr))
  exact mem_of_superset (inter_mem (d.open_source.mem_nhds hy) h)
    (fun z hz => ⟨hz.1, (mem_ball.mp hz.2).le⟩)

private theorem compact_window [ProperSpace F] {d : OpenPartialHomeomorph M F}
    {b : F} {r : ℝ} (h : closedBall b r ⊆ d.target) : IsCompact (window d b r) := by
  have he : window d b r = d.symm '' closedBall b r := by
    ext y
    constructor
    · intro hy
      exact ⟨d y, mem_closedBall.mpr hy.2, d.left_inv hy.1⟩
    rintro ⟨z, hz, rfl⟩
    refine ⟨d.map_target (h hz), ?_⟩
    rw [d.right_inv (h hz)]
    exact mem_closedBall.mp hz
  rw [he]
  exact (isCompact_closedBall _ _).image_of_continuousOn (d.symm.continuousOn.mono h)

private theorem stay_in_chart [ProperSpace E] [ProperSpace F] [T2Space M]
    {d : OpenPartialHomeomorph M F} {g : E → M} {a : E} {b : F} {ρ R K : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R) (hK : 0 ≤ K) (hsmall : K * ρ ≤ R)
    (ht : closedBall b (3 * R) ⊆ d.target)
    (hc : ∀ x ∈ closedBall a ρ, ContinuousAt g x)
    (hd : ∀ x ∈ closedBall a ρ, g x ∈ window d b (3 * R) →
      DifferentiableAt ℝ (d ∘ g) x ∧ ‖fderiv ℝ (d ∘ g) x‖ ≤ K)
    (ha : g a ∈ window d b R) :
    ∀ x ∈ closedBall a ρ, g x ∈ window d b (2 * R) := by
  have hcompact : IsCompact (window d b (2 * R)) := compact_window
    ((closedBall_subset_closedBall (by linarith : 2 * R ≤ 3 * R)).trans ht)
  have inside (x : E) (hx : x ∈ closedBall a ρ) (hw : g x ∈ window d b (2 * R)) :
      x ∈ interior (g ⁻¹' window d b (3 * R)) := by
    apply mem_interior_iff_mem_nhds.mpr
    exact (hc x hx).preimage_mem_nhds (window_mem hw.1 (hw.2.trans_lt (by linarith)))
  have shrink (s : ℝ) (hs : 0 < s) (hs' : s ≤ ρ)
      (hw : ∀ x ∈ ball a s, g x ∈ window d b (3 * R)) :
      ∀ x ∈ closedBall a s, g x ∈ window d b (2 * R) := by
    have sub : closedBall a s ⊆ closedBall a ρ := closedBall_subset_closedBall hs'
    have hreg (x : E) (hx : x ∈ ball a s) :=
      hd x (sub (ball_subset_closedBall hx)) (hw x hx)
    have him : g '' ball a s ⊆ window d b (2 * R) := by
      rintro _ ⟨x, hx, rfl⟩
      have hl := mean_dist (f := d ∘ g) (convex_ball a s)
        (fun y hy => (hreg y hy).1) (fun y hy => (hreg y hy).2) hx (mem_ball_self hs)
      change dist (d (g x)) (d (g a)) ≤ K * dist x a at hl
      have ht' := mul_le_mul_of_nonneg_left ((mem_ball.mp hx).le.trans hs') hK
      refine ⟨(hw x hx).1, ?_⟩
      linarith only [dist_triangle (d (g x)) (d (g a)) b, hl, ht', hsmall, ha.2]
    intro x hx
    have hcl : x ∈ closure (ball a s) := by
      rw [closure_ball a hs.ne']
      exact hx
    by_contra hout
    have ho : (window d b (2 * R))ᶜ ∈ 𝓝 (g x) :=
      hcompact.isClosed.isOpen_compl.mem_nhds hout
    have hf : ∃ᶠ y in 𝓝 x, y ∈ ball a s := mem_closure_iff_frequently.mp hcl
    apply hf
    filter_upwards [(hc x (sub hx)).preimage_mem_nhds ho] with y hy
    change g y ∉ window d b (2 * R) at hy
    intro hyball
    exact hy (him ⟨y, hyball, rfl⟩)
  apply shrink ρ hρ le_rfl
  intro x hx
  by_contra hn
  let bad := closedBall a ρ ∩ (interior (g ⁻¹' window d b (3 * R)))ᶜ
  have hb : IsCompact bad :=
    (isCompact_closedBall a ρ).inter_right isOpen_interior.isClosed_compl
  have hne : bad.Nonempty :=
    ⟨x, ball_subset_closedBall hx, fun h =>
      hn (show x ∈ g ⁻¹' window d b (3 * R) from interior_subset h)⟩
  have hdist : ContinuousOn (fun y : E => dist y a) bad :=
    (continuous_id.dist continuous_const).continuousOn
  obtain ⟨y, hy, hmin⟩ := hb.exists_isMinOn hne hdist
  have hgood : a ∈ interior (g ⁻¹' window d b (3 * R)) :=
    inside a (mem_closedBall_self hρ.le) ⟨ha.1, ha.2.trans (by linarith)⟩
  have hpos : 0 < dist y a := dist_pos.mpr (by
    intro h
    rw [h] at hy
    exact hy.2 hgood)
  have hstay : ∀ z ∈ ball a (dist y a), g z ∈ window d b (3 * R) := by
    intro z hz
    by_contra h
    have hz' : z ∈ bad := ⟨mem_closedBall.mpr
      ((mem_ball.mp hz).le.trans (mem_closedBall.mp hy.1)), fun hi =>
        h (show z ∈ g ⁻¹' window d b (3 * R) from interior_subset hi)⟩
    exact (not_le.mpr (mem_ball.mp hz)) (hmin hz')
  have hsh := shrink _ hpos (mem_closedBall.mp hy.1) hstay
  exact hy.2 (inside y hy.1 (hsh y (mem_closedBall.mpr le_rfl)))

private theorem cauchy_on_ball [ProperSpace E] {a : E} {r K : ℝ} {f : ℕ → E → F}
    (hr : 0 < r) (hK : 0 < K) (N : ℕ)
    (hlip : ∀ n ≥ N, ∀ z ∈ closedBall a r, ∀ y ∈ closedBall a r,
      dist (f n z) (f n y) ≤ K * dist z y)
    (hd : ∀ x ∈ closedBall a (r / 2), ∀ δ : ℝ, 0 < δ →
      ∃ y ∈ closedBall a r, dist y x < δ ∧ ∃ l : F, Tendsto (fun n => f n y) atTop (𝓝 l)) :
    SeqCauchyOn (closedBall a (r / 2)) f := by
  classical
  intro ε hε
  let δ := min (r / 2) (ε / (8 * K))
  have hδ : 0 < δ := lt_min (half_pos hr) (by positivity)
  have hδ₁ : δ ≤ r / 2 := min_le_left _ _
  have hδ₂ : K * (2 * δ) ≤ ε / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * K)).mp
      (show δ ≤ ε / (8 * K) from min_le_right _ _)
    linarith only [h]
  let S (n : ℕ) : Set E := {z | ∀ i ≥ n, ∀ j ≥ n, ‖f i z - f j z‖ ≤ ε}
  let U (n : ℕ) := interior (S n)
  have cover : closedBall a (r / 2) ⊆ ⋃ n, U n := by
    intro x hx
    obtain ⟨y, hy, hyx, l, hlim⟩ := hd x hx δ hδ
    have hh : ∀ᶠ n in atTop, dist (f n y) l < ε / 4 :=
      hlim.eventually (ball_mem_nhds l (by positivity : 0 < ε / 4))
    obtain ⟨M, hM⟩ := eventually_atTop.mp hh
    apply mem_iUnion.mpr
    refine ⟨max N M, mem_interior_iff_mem_nhds.mpr ?_⟩
    refine mem_of_superset (ball_mem_nhds x hδ) ?_
    intro z hz
    have hz' : z ∈ closedBall a r := mem_closedBall.mpr (by
      linarith only [dist_triangle z x a, mem_ball.mp hz, mem_closedBall.mp hx, hδ₁])
    have hzy : dist z y ≤ 2 * δ := by
      have h := dist_triangle z x y
      rw [dist_comm x y] at h
      linarith only [h, mem_ball.mp hz, hyx]
    have near (i : ℕ) (hi : max N M ≤ i) : dist (f i z) l ≤ ε / 2 := by
      have h₁ := hlip i ((le_max_left N M).trans hi) z hz' y hy
      have h₂ := mul_le_mul_of_nonneg_left hzy hK.le
      have h₃ := hM i ((le_max_right N M).trans hi)
      linarith only [dist_triangle (f i z) (f i y) l, h₁, h₂, h₃, hδ₂]
    intro i hi j hj
    rw [← dist_eq_norm]
    have h := dist_triangle (f i z) l (f j z)
    rw [dist_comm l (f j z)] at h
    linarith only [h, near i hi, near j hj]
  obtain ⟨t, ht⟩ := (isCompact_closedBall a (r / 2)).elim_finite_subcover
    U (fun _ => isOpen_interior) cover
  refine ⟨t.sup id, ?_⟩
  intro i hi j hj x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨hnt, hxn⟩ := mem_iUnion.mp hn
  have hle : n ≤ t.sup id := Finset.le_sup (f := id) hnt
  have hm : x ∈ S n := interior_subset hxn
  exact hm i (hle.trans hi) j (hle.trans hj)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

structure Patch (e : OpenPartialHomeomorph X E) (d : OpenPartialHomeomorph M F)
    (V : E → ι → E) (w : ℕ → X → M) (a : E) (r : ℝ) : Prop where
  radius : 0 < r
  inside : closedBall a r ⊆ e.target
  stay : ∃ T : Set M, IsCompact T ∧ T ⊆ d.source ∧
    ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ closedBall a r, w n (e.symm z) ∈ T
  cauchy : SeqCauchyOn (closedBall a r) (fun n => chartRep e d (w n))
  bounds : ∃ K H : ℝ, 0 ≤ H ∧ FrameBounds V (closedBall a r) K ∧
    ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ closedBall a r,
      ContDiffAt ℝ 2 (chartRep e d (w n)) z ∧
      ‖secondTrace (V z) (chartRep e d (w n)) z‖ ≤ H

/-- A target cluster point at p, together with convergence on a dense set,
produces a common coordinate patch for the entire tail of the sequence. -/
theorem compact_chart_patch [ProperSpace E] [ProperSpace F] [T2Space M]
    [DecidableEq ι] [DecidableEq κ]
    {e : OpenPartialHomeomorph X E} {d : OpenPartialHomeomorph M F}
    (A : MovingFrame E ι e.target) (B : MovingFrame F κ d.target) (w : ℕ → X → M)
    {p : X} {q : M} (hp : p ∈ e.source) (hq : q ∈ d.source)
    (hc : ∀ n, Continuous (w n))
    (hs : ∀ n z, z ∈ e.target → w n (e.symm z) ∈ d.source →
      ContDiffAt ℝ 2 (chartRep e d (w n)) z)
    (hb : ∀ S : Set X, S.Nonempty → IsCompact S → ∃ C : ℝ, ∀ n z,
      z ∈ e.target → e.symm z ∈ S → w n (e.symm z) ∈ d.source →
      jetSize A B (chartRep e d (w n)) z ≤ C)
    {D : Set X} (hD : Dense D)
    (hlim : ∀ x ∈ D, ∃ y : M, Tendsto (fun n => w n x) atTop (𝓝 y))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hcl : Tendsto (fun n => w (φ n) p) atTop (𝓝 q)) :
    ∃ r : ℝ, Patch e d A.vec w (e p) r := by
  let a := e p
  let b := d q
  obtain ⟨R₀, hR₀, hu⟩ := Metric.mem_nhds_iff.mp
    (e.open_target.mem_nhds (e.map_source hp))
  obtain ⟨s₀, hs₀, hv⟩ := Metric.mem_nhds_iff.mp
    (d.open_target.mem_nhds (d.map_source hq))
  let R := R₀ / 2
  let t := s₀ / 10
  have hR : 0 < R := half_pos hR₀
  have ht : 0 < t := by dsimp only [t]; positivity
  have hU : closedBall a R ⊆ e.target := fun z hz =>
    hu (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (half_lt_self hR₀)))
  have hT : closedBall b (9 * t) ⊆ d.target := by
    intro z hz
    exact hv (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by
      dsimp only [t]; linarith)))
  have him : IsCompact (e.symm '' closedBall a R) :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.symm.continuousOn.mono hU)
  obtain ⟨C, hC⟩ := hb (e.symm '' closedBall a R)
    ⟨e.symm a, a, mem_closedBall_self hR.le, rfl⟩ him
  obtain ⟨K, H, hK, hH, hV, hest⟩ := metric_chart_bounds A B
    (isCompact_closedBall a R) (convex_closedBall a R) hU
    (isCompact_closedBall b (9 * t)) hT C
  let g (n : ℕ) (z : E) := w n (e.symm z)
  let f (n : ℕ) := chartRep e d (w n)
  have hreg (n : ℕ) (z : E) (hz : z ∈ closedBall a R)
      (hw : g n z ∈ window d b (9 * t)) :
      ContDiffAt ℝ 2 (f n) z ∧ ‖fderiv ℝ (f n) z‖ ≤ H ∧
      ‖secondTrace (A.vec z) (f n) z‖ ≤ H := by
    refine ⟨hs n z (hU hz) hw.1, hest (f n) z hz (mem_closedBall.mpr hw.2) ?_⟩
    exact hC n z (hU hz) ⟨z, hz, rfl⟩ hw.1
  have trap {u : E} {ρ s : ℝ} (hρ : 0 < ρ) (hs' : 0 < s)
      (hu' : closedBall u ρ ⊆ closedBall a R) (hsmall : H * ρ ≤ s)
      (hs'' : 3 * s ≤ 9 * t) (n : ℕ) (hn : g n u ∈ window d b s) :
      ∀ z ∈ closedBall u ρ, g n z ∈ window d b (2 * s) := by
    refine stay_in_chart hρ hs' hH.le hsmall
      ((closedBall_subset_closedBall hs'').trans hT) ?_ ?_ hn
    · intro z hz
      exact (hc n).continuousAt.comp (e.symm.continuousAt (hU (hu' hz)))
    intro z hz hwin
    have hh := hreg n z (hu' hz) ⟨hwin.1, hwin.2.trans hs''⟩
    exact ⟨hh.1.differentiableAt (by norm_num), hh.2.1⟩
  let r := min (R / 3) (t / H)
  have hr : 0 < r := lt_min (by positivity) (div_pos ht hH)
  have hr₁ : 3 * r ≤ R := by
    have h : r ≤ R / 3 := min_le_left _ _
    linarith
  have hr₂ : H * r ≤ t := by
    rw [mul_comm]
    exact (le_div_iff₀ hH).mp (min_le_right _ _)
  have sub : closedBall a r ⊆ closedBall a R :=
    closedBall_subset_closedBall (by linarith)
  have hfirst : ∀ᶠ n in atTop, ∀ z ∈ closedBall a r,
      g (φ n) z ∈ window d b (2 * t) := by
    have hnb : ∀ᶠ y in 𝓝 q, y ∈ window d b t :=
      window_mem hq (by dsimp only [b]; simpa only [dist_self] using ht)
    filter_upwards [hcl.eventually hnb] with n hn
    apply trap hr ht sub hr₂ (by linarith) (φ n)
    simpa only [g, a, e.left_inv hp] using hn
  obtain ⟨y, _, hy, hDy⟩ := dense_chart hD e (e.map_source hp) hr
  obtain ⟨l, hl⟩ := hlim _ hDy
  have hl' : l ∈ window d b (2 * t) := by
    have hcpt := compact_window
      ((closedBall_subset_closedBall (by linarith : 2 * t ≤ 9 * t)).trans hT)
    exact hcpt.isClosed.mem_of_tendsto (hl.comp hφ.tendsto_atTop)
      (hfirst.mono (fun n hn => hn y (mem_closedBall.mpr hy.le)))
  have hnb : ∀ᶠ z in 𝓝 l, z ∈ window d b (3 * t) :=
    window_mem hl'.1 (hl'.2.trans_lt (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hl.eventually hnb)
  have sub' : closedBall y (2 * r) ⊆ closedBall a R := by
    intro z hz
    exact mem_closedBall.mpr (by
      linarith only [dist_triangle z y a, mem_closedBall.mp hz, hy, hr₁])
  have htail (n : ℕ) (hn : N ≤ n) (z : E) (hz : z ∈ closedBall a r) :
      g n z ∈ window d b (9 * t) := by
    have hz' : z ∈ closedBall y (2 * r) := by
      have h := dist_triangle z a y
      rw [dist_comm a y] at h
      exact mem_closedBall.mpr (by linarith only [h, mem_closedBall.mp hz, hy])
    have h := trap (show 0 < 2 * r by positivity) (show 0 < 3 * t by positivity)
      sub' (by linarith) (by linarith) n (hN n hn) z hz'
    exact ⟨h.1, h.2.trans (by linarith)⟩
  have reg (n : ℕ) (hn : N ≤ n) (z : E) (hz : z ∈ closedBall a r) :=
    hreg n z (sub hz) (htail n hn z hz)
  have small : closedBall a (r / 2) ⊆ closedBall a r :=
    closedBall_subset_closedBall (half_le_self hr.le)
  have hcompact : IsCompact (window d b (9 * t)) := compact_window hT
  refine ⟨r / 2, half_pos hr, small.trans (sub.trans hU), ?_, ?_, ?_⟩
  · exact ⟨window d b (9 * t), hcompact, fun _ h => h.1, N,
      fun n hn z hz => htail n hn z (small hz)⟩
  · apply cauchy_on_ball (f := f) hr hH N
    · intro n hn z hz z' hz'
      exact mean_dist (f := f n) (convex_closedBall a r)
        (fun u hu' => (reg n hn u hu').1.differentiableAt (by norm_num))
        (fun u hu' => (reg n hn u hu').2.1) hz hz'
    intro x hx δ hδ
    obtain ⟨z, _, hzx, hDz⟩ := dense_chart hD e (hU (sub (small hx)))
      (lt_min hδ (half_pos hr))
    have hz : z ∈ closedBall a r := mem_closedBall.mpr (by
      linarith only [dist_triangle z x a, (lt_min_iff.mp hzx).2, mem_closedBall.mp hx])
    obtain ⟨l', hl''⟩ := hlim _ hDz
    have hmem : l' ∈ window d b (9 * t) := hcompact.isClosed.mem_of_tendsto hl''
      (eventually_atTop.mpr ⟨N, fun n hn => htail n hn z hz⟩)
    exact ⟨z, hz, (lt_min_iff.mp hzx).1, d l',
      (d.continuousAt hmem.1).tendsto.comp hl''⟩
  · refine ⟨K, H, hH.le, hV.mono (small.trans sub), N, ?_⟩
    intro n hn z hz
    exact ⟨(reg n hn z (small hz)).1, (reg n hn z (small hz)).2.2⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.LocalCompactness

end