import ComplexFiberBundle.Geometry.Mabuchi.KahlerProbeLimits
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Choose

/-!
Li–Sheng, arXiv 2602.13838v3, §5, proof of Lemma 5.26 near line 2205.

We use H0 with its imported smooth topology. A finite collection of compact
coordinate neighborhoods covers the fiber. At a given form we select the
countable family of centered probes in basis directions on those sets.
The tensor transformation law and the chain rule transfer convergence of
these probes to every smooth probe. This supplies a sequence approaching
each point in a closure. A convergent sequence together with its limit
then gives the compact set needed for the closedness test.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold Topology ContDiff BigOperators
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass
open NzLean.NonlinearHarmonicMetrics.KahlerMetricRealization

namespace ComplexFiberBundle.Geometry.Mabuchi

open ScalarJets KahlerTests

set_option maxHeartbeats 2700000

private lemma selectFromClosure {A P I : Type*} [TopologicalSpace A] [Countable I]
    (F : A → P → ℝ) (hc : Continuous F) (Q : I → P)
    {s : Set A} {x : A} (hx : x ∈ closure s) :
    ∃ u : ℕ → A, (∀ n, u n ∈ s) ∧
      ∀ j : I, Tendsto (fun n => F (u n) (Q j)) atTop (𝓝 (F x (Q j))) := by
  classical
  let f : A → I → ℝ := fun a j => F a (Q j)
  have hf : Continuous f := continuous_pi fun j => (continuous_apply (Q j)).comp hc
  have hs : s ⊆ f ⁻¹' closure (f '' s) := by
    intro a ha
    exact subset_closure ⟨a, ha, rfl⟩
  have hm : f x ∈ closure (f '' s) :=
    closure_minimal hs (isClosed_closure.preimage hf) hx
  obtain ⟨v, hv, hl⟩ := mem_closure_iff_seq_limit.mp hm
  have hv' (i : ℕ) : ∃ a ∈ s, f a = v i := hv i
  choose u hu he using hv'
  have hlim : Tendsto (f ∘ u) atTop (𝓝 (f x)) := by
    rw [show f ∘ u = v from funext he]
    exact hl
  exact ⟨u, hu, fun j => tendsto_pi_nhds.mp hlim j⟩

private lemma closedDetection {A : Type*} [TopologicalSpace A] [T2Space A]
    (s : Set A)
    (hseq : ∀ x ∈ closure s, ∃ u : ℕ → A,
      (∀ n, u n ∈ s) ∧ Tendsto u atTop (𝓝 x)) :
    IsClosed s ↔ ∀ D : Set A, IsCompact D → IsCompact (s ∩ D) := by
  constructor
  · intro hs D hD
    exact hD.of_isClosed_subset (hs.inter hD.isClosed) Set.inter_subset_right
  · intro h
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨u, hu, hl⟩ := hseq x hx
    have hD : IsCompact (insert x (Set.range u)) :=
      hl.isCompact_insert_range
    have hm : ∀ᶠ n in atTop, u n ∈ s ∩ insert x (Set.range u) :=
      Eventually.of_forall fun n => ⟨hu n, Or.inr ⟨n, rfl⟩⟩
    exact ((h _ hD).isClosed.mem_of_tendsto hl hm).1

private lemma finitePatches (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace Y] [ChartedSpace E Y] [CompactSpace Y] :
    ∃ (K : Y → Set E) (s : Finset Y), (∀ a, IsCompact (K a)) ∧
      (∀ a, K a ⊆ (chartAt E a).target) ∧
      ∀ y : Y, ∃ b : ↥s, y ∈ (chartAt E b.val).source ∧
        chartAt E b.val y ∈ interior (K b.val) := by
  classical
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  have pt (a : Y) : ∃ K : Set E, IsCompact K ∧ K ⊆ (chartAt E a).target ∧
      chartAt E a a ∈ interior K := by
    have ht := (chartAt E a).open_target.mem_nhds
      ((chartAt E a).map_source (mem_chart_source E a))
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
    exact ⟨Metric.closedBall (chartAt E a a) r, isCompact_closedBall _ _, hsub,
      mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hr)⟩
  choose K hc hi hm using pt
  let V (a : Y) := interior ((chartAt E a).source ∩
    (chartAt E a) ⁻¹' interior (K a))
  have hV (a : Y) : a ∈ V a := by
    have ha := mem_chart_source E a
    apply mem_interior_iff_mem_nhds.mpr
    exact inter_mem ((chartAt E a).open_source.mem_nhds ha)
      ((chartAt E a).continuousAt ha (isOpen_interior.mem_nhds (hm a)))
  have hU : (Set.univ : Set Y) ⊆ ⋃ a : Y, V a :=
    fun y _ => Set.mem_iUnion.mpr ⟨y, hV y⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V
    (fun _ => isOpen_interior) hU
  refine ⟨K, s, hc, hi, ?_⟩
  intro y
  obtain ⟨b, hb, hy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  exact ⟨⟨b, hb⟩, interior_subset hy⟩

section Coordinates

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

private lemma overlap (a b : Y) {t : E} (ha : t ∈ (chartAt E a).target)
    (hb : (chartAt E a).symm t ∈ (chartAt E b).source) :
    ∀ᶠ y in 𝓝 t, y ∈ (chartAt E a).target ∧
      (chartAt E a).symm y ∈ (chartAt E b).source :=
  ((chartAt E a).symm.trans (chartAt E b)).open_source.mem_nhds ⟨ha, hb⟩

private lemma expandBilinear [FiniteDimensional ℝ E] (B : Bil E) (u v : E) :
    B u v = ∑ r, ∑ s, coord E r u *
      (coord E s v * B (vec E r) (vec E s)) := by
  calc
    B u v = ∑ r, coord E r u * B (vec E r) v := expandLinear (B.flip v) u
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [expandLinear (B (vec E r)) v, Finset.mul_sum]

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ Y]

private lemma transitionSmooth (a b : Y) {t : E} (ha : t ∈ (chartAt E a).target)
    (hb : (chartAt E a).symm t ∈ (chartAt E b).source) :
    ContDiffAt ℝ ∞ (coordinates E id a b) t := by
  have hin : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E a).symm t := by
    first
      | apply contMDiffAt_chart_symm
        exact ha
      | refine ContMDiffOn.contMDiffAt ?_ ((chartAt E a).open_target.mem_nhds ha)
        apply contMDiffOn_chart_symm
  have hout : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E b) ((chartAt E a).symm t) := by
    first
      | apply contMDiffAt_chart
        exact hb
      | refine ContMDiffOn.contMDiffAt ?_ ((chartAt E b).open_source.mem_nhds hb)
        apply contMDiffOn_chart
  have h : ContDiffAt ℂ ∞ (coordinates E id a b) t :=
    contMDiffAt_iff_contDiffAt.mp (hout.comp t hin)
  first
    | exact h.restrict_scalars ℝ
    | exact h.restrictScalars ℝ

/-- The differential of a change of coordinates acts on both tensor slots. -/
private lemma changeCoeff (q : Y → Bil E) (a b : Y) (u v : E) {t : E}
    (ha : t ∈ (chartAt E a).target)
    (hb : (chartAt E a).symm t ∈ (chartAt E b).source) :
    coeff q a u v t = twoChart q b (coordinates E id a b t)
      (fderiv ℝ (coordinates E id a b) t u)
      (fderiv ℝ (coordinates E id a b) t v) := by
  let y := (chartAt E a).symm t
  let g := coordinates E id a b
  have hy : (chartAt E b).symm (g t) = y := (chartAt E b).left_inv hb
  have ht : g t ∈ (chartAt E b).target := (chartAt E b).map_source hb
  have hys : (chartAt E b).symm (g t) ∈ (chartAt E y).source := by
    rw [hy]
    exact mem_chart_source E y
  have he : coordinates E id a y =ᶠ[𝓝 t] (coordinates E id b y ∘ g) := by
    filter_upwards [overlap a b ha hb] with r hr
    exact (congrArg (fun p : Y => chartAt E y p) ((chartAt E b).left_inv hr.2)).symm
  have hd : chartD a t = (chartD b (g t)).comp (fderiv ℝ g t) := by
    change fderiv ℝ (coordinates E id a y) t =
      (fderiv ℝ (coordinates E id b ((chartAt E b).symm (g t))) (g t)).comp _
    rw [hy]
    have h₁ : DifferentiableAt ℝ g t :=
      (transitionSmooth a b ha hb).differentiableAt (by simp)
    have h₂ := (transitionSmooth b y ht hys).differentiableAt (by simp)
    exact he.fderiv_eq.trans (h₂.hasFDerivAt.comp t h₁.hasFDerivAt).fderiv
  change q y (chartD a t u) (chartD a t v) =
    q ((chartAt E b).symm (g t)) (chartD b (g t) (fderiv ℝ g t u))
      (chartD b (g t) (fderiv ℝ g t v))
  simp only [hd, hy, ContinuousLinearMap.comp_apply]

variable [FiniteDimensional ℝ E] {w0 : Y → Bil E}

/-- The compact set in the selected chart contains the image of the limit
point in its interior. Every moving point therefore eventually lies in the
part of that chart controlled by the centered probes. -/
private lemma localDecay (η : ↥(H0 w0)) (f : ℕ → ↥(H0 w0))
    (a b : Y) (K : Set E) (hc : IsCompact K) (hi : K ⊆ (chartAt E b).target)
    (hp : ∀ r s : Index E, ∀ n : ℕ,
      Tendsto (fun i => probeValue (f i).val
        (centred η b K hc hi (vec E r) (vec E s) n)) atTop
          (𝓝 (probeValue η.val (centred η b K hc hi (vec E r) (vec E s) n))))
    (u v : E) {x : E} {z : ℕ → E} (ha : x ∈ (chartAt E a).target)
    (hb : (chartAt E a).symm x ∈ (chartAt E b).source)
    (hm : coordinates E id a b x ∈ interior K) (hz : Tendsto z atTop (𝓝 x)) :
    JetDecay x z (fun i t => coeff (f i).val a u v t - coeff η.val a u v t) := by
  let g := coordinates E id a b
  have hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y :=
    (overlap a b ha hb).mono fun _ h => transitionSmooth a b h.1 h.2
  have hK : ∀ᶠ i in atTop, g (z i) ∈ K :=
    (hg.self_of_nhds.continuousAt.tendsto.comp hz) (mem_interior_iff_mem_nhds.mp hm)
  let C (r s : Index E) (i : ℕ) (t : E) :=
    coeff (f i).val b (vec E r) (vec E s) t - coeff η.val b (vec E r) (vec E s) t
  have hC (r s : Index E) : JetDecay x z (fun i t => C r s i (g t)) := by
    refine JetDecay.pull g (C r s) hg ?_ ?_
    · filter_upwards [overlap a b ha hb] with t ht
      intro i
      have ht' : g t ∈ (chartAt E b).target := (chartAt E b).map_source ht.2
      exact (coeffSmooth (f i) b (vec E r) (vec E s) ht').sub
        (coeffSmooth η b (vec E r) (vec E s) ht')
    · intro n
      exact testJet η f b K hc hi (vec E r) (vec E s) n
        (fun i => g (z i)) hK (hp r s n)
  let W (w : E) (r : Index E) (t : E) := coord E r (fderiv ℝ g t w)
  have hW (w : E) (r : Index E) : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ ∞ (W w r) t :=
    hg.mono fun _ ht => entrySmooth ht w r
  let B (r s : Index E) (i : ℕ) (t : E) := W u r t * (W v s t * C r s i (g t))
  have hB (r s : Index E) : JetDecay x z (B r s) :=
    JetDecay.weight (W u r) (hW u r)
      (JetDecay.weight (W v s) (hW v s) (hC r s))
  have hsum : JetDecay x z (fun i t => ∑ r, ∑ s, B r s i t) :=
    JetDecay.sum (fun r i t => ∑ s, B r s i t)
      (fun r => JetDecay.sum (B r) (hB r) Finset.univ) Finset.univ
  refine hsum.congr ?_
  filter_upwards [overlap a b ha hb] with t ht
  intro i
  rw [changeCoeff (f i).val a b u v ht.1 ht.2,
    changeCoeff η.val a b u v ht.1 ht.2]
  exact (expandBilinear (twoChart (f i).val b (g t) - twoChart η.val b (g t))
    (fderiv ℝ g t u) (fderiv ℝ g t v)).symm

end Coordinates

/-- On the smooth space of Kähler representatives of the fixed real
cohomology class, a subset is closed exactly when its intersection with
every compact subset is compact. The complex manifold is presented by
its finite-dimensional smooth complex atlas. -/
theorem kahler_isClosed_iff_compact_inter
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [T2Space Y] [CompactSpace Y]
    [IsManifold 𝓘(ℂ,E) ∞ Y]
    (w0 : Y → Bil E) (_hw0 : IsKahler w0) (S : Set ↥(H0 w0)) :
    letI : TopologicalSpace ↥(H0 w0) := smoothTopology (H0 w0)
    IsClosed S ↔ ∀ D : Set ↥(H0 w0), IsCompact D → IsCompact (S ∩ D) := by
  classical
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : TopologicalSpace ↥(H0 w0) := smoothTopology (H0 w0)
  change IsClosed S ↔ ∀ D : Set ↥(H0 w0), IsCompact D → IsCompact (S ∩ D)
  let P := fun q : ↥(H0 w0) => probeValue q.val
  have he : Topology.IsEmbedding P := ⟨⟨rfl⟩, probeInjective w0⟩
  letI : T2Space ↥(H0 w0) := he.t2Space
  obtain ⟨K, s, hc, hi, hcover⟩ := finitePatches E Y
  apply closedDetection S
  intro η hη
  let Q : (↥s × Index E × Index E × ℕ) → Probe E Y := fun j =>
    centred η j.1.val (K j.1.val) (hc j.1.val) (hi j.1.val)
      (vec E j.2.1) (vec E j.2.2.1) j.2.2.2
  obtain ⟨f, hf, htests⟩ := selectFromClosure P he.continuous Q hη
  refine ⟨f, hf, ?_⟩
  have hlim : Tendsto (P ∘ f) atTop (𝓝 (P η)) := by
    apply tendsto_pi_nhds.mpr
    intro p
    apply probeLimit η f p
    intro φ hφ z _ x hx hz
    obtain ⟨b, hb, hm⟩ := hcover ((chartAt E p.a).symm x)
    refine localDecay η (f ∘ φ) p.a b.val (K b.val) (hc b.val) (hi b.val)
      ?_ p.u p.v (p.inside hx) hb hm hz
    intro r t n
    exact (htests (b, r, t, n)).comp hφ
  exact he.1.tendsto_nhds_iff.mpr hlim

end ComplexFiberBundle.Geometry.Mabuchi

end
