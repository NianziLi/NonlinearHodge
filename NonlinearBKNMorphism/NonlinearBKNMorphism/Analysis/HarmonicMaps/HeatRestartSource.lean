import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatLocalSourceSystem
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatRestartCoordinates


noncomputable section
open Filter Set
open scoped Topology ContDiff Manifold
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

open CompactRealFormMetricDescent Hadamard Hadamard.GeodesicallyComplete Parabolic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open Metric
variable {S D Y : Type*} [TopologicalSpace S] [TopologicalSpace D] [TopologicalSpace Y]
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E S] [ChartedSpace E D]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
  {Γ : Type*} [Group Γ] [MulAction Γ D]
  {π : D → S} {f : D → Y} {m : Y → Bil F} {L : Γ → Y → Y}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ,E) ∞ D] [IsManifold 𝓘(ℝ,E) ∞ S]

namespace HeatCover
variable (P : HeatCover E F π f)
  (g : D → Bil E)
  (c : Fin P.count → E → Fin (Module.finrank ℝ E) → E)
  (C : GeodesicallyComplete m)

/-- Reaction for the increment about a fixed section along f. -/
def incrementSource (b : Fin P.count → E → F) (i : Fin P.count) (x : E)
    (z : HeatJet E F) : F :=
  P.localSource g c C i x (z + P.backgroundJet g c b i x)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ S] in
lemma incrementSource_support (b : Fin P.count → E → F) (i : Fin P.count) (x : E)
    (hx : x ∉ ball (P.patch i).center (2*(P.patch i).r)) (z : HeatJet E F) :
    P.incrementSource g c C b i x z = 0 :=
  P.localSource_support g c C i x
    (fun h => hx (ball_subset_ball (by linarith [(P.patch i).hr]) h)) _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ S] in
private lemma increment_difference (b : Fin P.count → E → F) (i : Fin P.count)
    {x : E} (hx : x ∈ ball (P.patch i).center (2*(P.patch i).r))
    (y z : HeatJet E F) :
    let A : HeatJet E F := (b i x,fderiv ℝ (b i) x,0)
    P.incrementSource g c C b i x y - P.incrementSource g c C b i x z =
      P.localSource g c C i x (y+A) - P.localSource g c C i x (z+A) := by
  intro A
  simp only [incrementSource,localSource_apply _ _ _ _ _ hx,← smul_sub,jetDemand,
    Prod.fst_add,Prod.snd_add,backgroundJet,A]
  congr 1
  abel

variable [T2Space Y]

/-- On bounded sets of values and first derivatives, the Lipschitz
constant of the increment reaction is independent of the second
derivatives of the background. -/
theorem increment_lipschitz (H : HeatDeck (E:=E) π f m L) (hn : NPC m)
    (hg : IsSmoothRiemannianMetric E g) (hm : IsSmoothRiemannianMetric F m)
    (hc : ∀ i x, x ∈ ball (P.patch i).center (3*(P.patch i).r) →
      ∀ k, ContDiffAt ℝ ∞ (fun z => c i z k) x)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ l : ℝ, 0 ≤ l ∧ ∀ (b : Fin P.count → E → F),
      (∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
        ‖b i x‖ ≤ M ∧ ‖fderiv ℝ (b i) x‖ ≤ M) →
      ∀ i x y z, ‖y‖ ≤ 1 → ‖z‖ ≤ 1 →
        ‖P.incrementSource g c C b i x y - P.incrementSource g c C b i x z‖ ≤ l * ‖y-z‖ := by
  let K := fun i => closedBall (P.patch i).center (2*(P.patch i).r) ×ˢ
    closedBall (0:HeatJet E F) (1+M)
  have hK (i : Fin P.count) : IsCompact (K i) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hcv (i : Fin P.count) : Convex ℝ (K i) :=
    (convex_closedBall _ _).prod (convex_closedBall _ _)
  choose l hl using fun i => (P.localSource_smooth g c C H hn hg hm hc i).contDiffOn
    |>.exists_lipschitzOnWith (by simp) (hcv i) (hK i)
  obtain ⟨B,hB⟩ := Finite.bddAbove_range (fun i => (l i : ℝ))
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro b hb i x y z hy hz
  by_cases hx : x ∈ ball (P.patch i).center (2*(P.patch i).r)
  · let A : HeatJet E F := (b i x,fderiv ℝ (b i) x,0)
    have hA : ‖A‖ ≤ M := by
      simp only [A,Prod.norm_def,norm_zero,max_le_iff]
      exact ⟨(hb i x hx).1,(hb i x hx).2,hM⟩
    have hmem (w : HeatJet E F) (hw : ‖w‖ ≤ 1) : (x,w+A) ∈ K i := by
      refine ⟨ball_subset_closedBall hx,?_⟩
      rw [mem_closedBall,dist_zero_right]
      exact (norm_add_le w A).trans (add_le_add hw hA)
    have h := (hl i).dist_le_mul _ (hmem y hy) _ (hmem z hz)
    rw [dist_eq_norm,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm,
      add_sub_add_right_eq_sub] at h
    rw [P.increment_difference g c C b i hx y z]
    exact h.trans (mul_le_mul_of_nonneg_right
      ((hB ⟨i,rfl⟩).trans (le_max_right _ _)) (norm_nonneg _))
  · rw [P.incrementSource_support g c C b i x hx,P.incrementSource_support g c C b i x hx,
      sub_zero,norm_zero]
    exact mul_nonneg (le_max_left _ _) (norm_nonneg _)

theorem increment_smooth (H : HeatDeck (E:=E) π f m L) (hn : NPC m)
    (hg : IsSmoothRiemannianMetric E g) (hm : IsSmoothRiemannianMetric F m)
    (hc : ∀ i x, x ∈ ball (P.patch i).center (3*(P.patch i).r) →
      ∀ k, ContDiffAt ℝ ∞ (fun z => c i z k) x)
    (b : Fin P.count → E → F)
    (hb : ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      ContDiffAt ℝ ∞ (b i) x) (i : Fin P.count) :
    ContDiff ℝ ∞ (Function.uncurry (P.incrementSource g c C b i)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let A := P.patch i
  by_cases hx : z.1 ∈ ball A.center (2*A.r)
  · have h₃ : z.1 ∈ ball A.center (3*A.r) := ball_subset_ball (by linarith [A.hr]) hx
    have h₄ : z.1 ∈ ball A.center (4*A.r) := ball_subset_ball (by linarith [A.hr]) hx
    have hΓ := (P.metricPatch_smooth g hg (i:=i) h₄).2
    have hb' := hb i z.1 hx
    have hj : ContDiffAt ℝ ∞ (P.backgroundJet g c b i) z.1 :=
      hb'.prodMk ((hb'.fderiv_right (by simp)).prodMk
        (metricLaplacian_smooth hΓ (hc i _ h₃) hb').neg)
    let p := fun y : E × HeatJet E F => (y.1,y.2 + P.backgroundJet g c b i y.1)
    have hp : ContDiffAt ℝ ∞ p z :=
      contDiffAt_fst.prodMk (contDiffAt_snd.add (hj.comp z contDiffAt_fst))
    exact (P.localSource_smooth g c C H hn hg hm hc i).contDiffAt.comp z hp
  · have hz : z.1 ∈ (closedBall A.center A.r)ᶜ :=
      fun h => hx (closedBall_subset_ball (by linarith [A.hr]) h)
    apply (contDiffAt_const (c:=(0:F))).congr_of_eventuallyEq
    filter_upwards [(continuousAt_fst (p:=z)) (isClosed_closedBall.isOpen_compl.mem_nhds hz)]
      with w hw
    exact P.localSource_support g c C i w.1 (fun h => hw (ball_subset_closedBall h)) _

variable [SimplyConnectedSpace Y] (hn : NPC m)

/-- Local coordinates of the fixed time slice serving as background. -/
def restartSlice (U : D × ℝ → Y) (s : ℝ) (i : Fin P.count) (x : E) : F :=
  P.restartCoordinates C hn U i (x,s)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ S] in
/-- At zero increment the old equation reduces the reaction to precisely
the old velocity multiplied by the partition coefficient. -/
lemma restartSource_zero (H : HeatDeck (E:=E) π f m L)
    (hg : IsSmoothRiemannianMetric E g) (hm : IsSmoothRiemannianMetric F m)
    {I : Set ℝ} (ho : IsOpen I) {U : D × ℝ → Y} {e q : D × ℝ → ℝ}
    (h : MetricHeatFlowOn g m U e q I)
    {s : ℝ} (hs : s ∈ I) (i : Fin P.count) {x : E}
    (hx : x ∈ ball (P.patch i).center (2*(P.patch i).r))
    (hc : SpatialFrame (metricInChart g (P.patch i).p) x (c i x)) :
    P.incrementSource g c C (P.restartSlice C hn U s) i x 0 =
      P.χ i ((P.patch i).base.symm x) •
        deriv (fun t => P.restartCoordinates C hn U i (x,t)) s := by
  have hf := P.restartCoordinates_equation C hn H hg hm ho h i x s hx hs (c i) hc
  have he := P.backgroundJet_eq_velocity g c C (v:=P.restartCoordinates C hn U) i x s hf
  unfold incrementSource restartSlice
  rw [zero_add,P.localSource_apply g c C i hx]
  congr 1
  unfold jetDemand
  rw [he]
  simp only [jetDemand,backgroundJet,sub_zero]
  abel

/-- Uniform constants for restarting on any slice with bounded frame
values, spatial derivatives and velocities. -/
theorem restartSource_bounds (H : HeatDeck (E:=E) π f m L)
    (hg : IsSmoothRiemannianMetric E g) (hm : IsSmoothRiemannianMetric F m)
    (hc : ∀ i x, x ∈ ball (P.patch i).center (3*(P.patch i).r) →
      ∀ k, ContDiffAt ℝ ∞ (fun z => c i z k) x)
    (hortho : ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      SpatialFrame (metricInChart g (P.patch i).p) x (c i x)) {M : ℝ} (hM : 0 ≤ M) :
    ∃ l : ℝ, 0 ≤ l ∧ ∀ (I : Set ℝ) (U : D × ℝ → Y) (e q : D × ℝ → ℝ),
      IsOpen I → MetricHeatFlowOn g m U e q I → ∀ s ∈ I,
      (∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
        let v := P.restartCoordinates C hn U i
        ‖v (x,s)‖ ≤ M ∧ ‖fderiv ℝ (fun y => v (y,s)) x‖ ≤ M ∧
        ‖deriv (fun t => v (x,t)) s‖ ≤ M) →
      let N := P.incrementSource g c C (P.restartSlice C hn U s)
      (∀ i, ContDiff ℝ ∞ (Function.uncurry (N i))) ∧
      (∀ i x, ‖N i x 0‖ ≤ M) ∧
      (∀ i x y z, ‖y‖ ≤ 1 → ‖z‖ ≤ 1 → ‖N i x y - N i x z‖ ≤ l * ‖y-z‖) ∧
      ∀ i x, x ∉ ball (P.patch i).center (2*(P.patch i).r) → ∀ z, N i x z = 0 := by
  obtain ⟨l,hl,hL⟩ := P.increment_lipschitz g c C H hn hg hm hc hM
  refine ⟨l,hl,?_⟩
  intro I U e q ho h s hs hb N
  let b := P.restartSlice C hn U s
  have hv (i : Fin P.count) (x : E) (hx : x ∈ ball (P.patch i).center (2*(P.patch i).r)) :
      ContDiffAt ℝ ∞ (b i) x :=
    (P.restartCoordinates_smooth C hn H ho h i x s hx hs).comp x
      (f:=fun y => (y,s)) (contDiffAt_id.prodMk contDiffAt_const)
  refine ⟨P.increment_smooth g c C H hn hg hm hc b hv,?_,
    hL b (fun i x hx => ⟨(hb i x hx).1,(hb i x hx).2.1⟩),
    P.incrementSource_support g c C b⟩
  intro i x
  by_cases hx : x ∈ ball (P.patch i).center (2*(P.patch i).r)
  · change ‖P.incrementSource g c C (P.restartSlice C hn U s) i x 0‖ ≤ M
    rw [P.restartSource_zero g c C hn H hg hm ho h hs i hx (hortho i x hx),norm_smul,
      Real.norm_of_nonneg (P.boundχ i _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (P.boundχ i _).2).trans (hb i x hx).2.2
  · change ‖P.incrementSource g c C b i x 0‖ ≤ M
    rwa [P.incrementSource_support g c C b i x hx,norm_zero]

end HeatCover

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
