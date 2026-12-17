import ComplexFiberBundle.Geometry.Mabuchi.MovingScalarJets
import ComplexFiberBundle.Geometry.Mabuchi.KahlerMetricRealization
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Abel

/-!
Li–Sheng, arXiv 2602.13838v3, §5, proof of Lemma 5.26 near line 2205.
We use the compact scalar probes of the project's Kähler metric realization.
A centered probe controls the jet of the difference everywhere on its
compact set. Conversely convergence at moving points controls a whole
probe by extracting a convergent subsequence of maximizing points.
-/

noncomputable section

open Set Filter
open scoped Manifold Topology ContDiff BigOperators
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass
open NzLean.NonlinearHarmonicMetrics.KahlerMetricRealization
open ComplexFiberBundle.Geometry.Mabuchi.ScalarJets

namespace ComplexFiberBundle.Geometry.Mabuchi.KahlerTests

set_option maxHeartbeats 2700000

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
  {w0 : Y → Bil E}

def coeff (q : Y → Bil E) (a : Y) (u v : E) (z : E) : ℝ :=
  twoChart q a z u v

theorem coeffSmooth (q : ↥(H0 w0)) (a : Y) (u v : E) {z : E}
    (hz : z ∈ (chartAt E a).target) : ContDiffAt ℝ ∞ (coeff q.val a u v) z := by
  have h : ContDiffAt ℝ ∞ (twoChart q.val a) z := by
    first
      | exact q.property.1.1.2.1 a z hz
      | exact (q.property.1.1.2 a z hz).1
      | exact q.property.1.1.2 a z hz
  have hu : ContDiffAt ℝ ∞ (fun t => twoChart q.val a t u) z :=
    h.clm_apply contDiffAt_const
  exact hu.clm_apply contDiffAt_const

/-- The scalar probe centered at the corresponding coefficient of η. -/
def centred (η : ↥(H0 w0)) (a : Y) (K : Set E) (hc : IsCompact K)
    (hi : K ⊆ (chartAt E a).target) (u v : E) (n : ℕ) : Probe E Y where
  a := a
  n := n
  K := K
  compact := hc
  inside := hi
  center := coeff η.val a u v
  smooth := fun _ hz => coeffSmooth η a u v hz
  u := u
  v := v

private def err (q : ↥(H0 w0)) (p : Probe E Y) (z : E) : ℝ :=
  coeff q.val p.a p.u p.v z - p.center z

private def size (q : ↥(H0 w0)) (p : Probe E Y) (z : E) : ℝ :=
  ‖iteratedFDeriv ℝ p.n (err q p) z‖

private lemma errSmooth (q : ↥(H0 w0)) (p : Probe E Y) {z : E} (hz : z ∈ p.K) :
    ∀ᶠ t in 𝓝 z, ContDiffAt ℝ ∞ (err q p) t := by
  filter_upwards [(chartAt E p.a).open_target.mem_nhds (p.inside hz)] with t ht
  exact (coeffSmooth q p.a p.u p.v ht).sub (p.smooth t ht)

/-- The zero extension used by the imported probes agrees with the chart
coefficient on the open chart target. Locality of the differential gives
agreement of every jet there, hence on the compact probe set. -/
private lemma probeJet (q : ↥(H0 w0)) (p : Probe E Y) (n : ℕ) :
    EqOn (iteratedFDeriv ℝ n
      (fun x => coefficient q.val p.a p.u p.v x - p.center x))
      (iteratedFDeriv ℝ n (err q p)) (chartAt E p.a).target := by
  induction n with
  | zero =>
    intro y hy
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [iteratedFDeriv_zero_apply, coefficient, ite_eq_left hy, err, coeff]
  | succ n ih =>
    intro y hy
    have he : iteratedFDeriv ℝ n
        (fun x => coefficient q.val p.a p.u p.v x - p.center x) =ᶠ[𝓝 y]
          iteratedFDeriv ℝ n (err q p) := by
      filter_upwards [(chartAt E p.a).open_target.mem_nhds hy] with t ht
      exact ih ht
    have hd : fderiv ℝ (iteratedFDeriv ℝ n
        (fun x => coefficient q.val p.a p.u p.v x - p.center x)) y =
        fderiv ℝ (iteratedFDeriv ℝ n (err q p)) y := he.fderiv_eq
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [iteratedFDeriv_succ_apply_left, hd]

/-- A maximizing point of the chart jet norm realizes the defining
supremum of the corresponding smooth probe. -/
private lemma valueAtMax (q : ↥(H0 w0)) (p : Probe E Y) {z : E} (hz : z ∈ p.K)
    (hm : ∀ t ∈ p.K, size q p t ≤ size q p z) :
    probeValue q.val p = size q p z := by
  let F : E → ℝ := fun t => ‖iteratedFDeriv ℝ p.n
    (fun x => coefficient q.val p.a p.u p.v x - p.center x) t‖
  have he : EqOn F (size q p) p.K := by
    intro t ht
    exact congrArg (fun A : Jet E p.n => ‖A‖) (probeJet q p p.n (p.inside ht))
  change sSup (F '' p.K) = size q p z
  have hmax : IsGreatest (F '' p.K) (size q p z) := by
    refine ⟨⟨z, hz, he hz⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (he ht).le.trans (hm t ht)
  exact le_antisymm (csSup_le ⟨_, hmax.1⟩ (fun _ hr => hmax.2 hr))
    (le_csSup ⟨_, hmax.2⟩ hmax.1)

private lemma peak (q : ↥(H0 w0)) (p : Probe E Y) (h : p.K.Nonempty) :
    ∃ z ∈ p.K, probeValue q.val p = size q p z ∧
      ∀ t ∈ p.K, size q p t ≤ size q p z := by
  have hc : ContinuousOn (size q p) p.K := by
    intro z hz
    exact (smoothJet (errSmooth q p hz).self_of_nhds p.n).continuousAt.norm.continuousWithinAt
  obtain ⟨z, hz, hmax⟩ := p.compact.exists_isMaxOn h hc
  have hm : ∀ t ∈ p.K, size q p t ≤ size q p z := fun _ ht => hmax ht
  exact ⟨z, hz, valueAtMax q p hz hm, hm⟩

private lemma size_le (q : ↥(H0 w0)) (p : Probe E Y) {z : E} (hz : z ∈ p.K) :
    size q p z ≤ probeValue q.val p := by
  obtain ⟨t, _, he, hm⟩ := peak q p ⟨z, hz⟩
  rw [he]
  exact hm z hz

private lemma centreZero (η : ↥(H0 w0)) (a : Y) (K : Set E) (hc : IsCompact K)
    (hi : K ⊆ (chartAt E a).target) (u v : E) (n : ℕ) (hn : K.Nonempty) :
    probeValue η.val (centred η a K hc hi u v n) = 0 := by
  obtain ⟨z, hz, he, _⟩ := peak η (centred η a K hc hi u v n) hn
  refine he.trans ?_
  have hs : ∀ᶠ t in 𝓝 z, ContDiffAt ℝ ∞ (coeff η.val a u v) t := by
    filter_upwards [(chartAt E a).open_target.mem_nhds (hi hz)] with t ht
    exact coeffSmooth η a u v ht
  change ‖iteratedFDeriv ℝ n (fun t => coeff η.val a u v t - coeff η.val a u v t) z‖ = 0
  rw [jetSub hs hs, sub_self, norm_zero]

theorem testJet (η : ↥(H0 w0)) (f : ℕ → ↥(H0 w0))
    (a : Y) (K : Set E) (hc : IsCompact K)
    (hi : K ⊆ (chartAt E a).target) (u v : E) (n : ℕ) (z : ℕ → E)
    (hz : ∀ᶠ i in atTop, z i ∈ K)
    (ht : Tendsto (fun i => probeValue (f i).val (centred η a K hc hi u v n))
      atTop (𝓝 (probeValue η.val (centred η a K hc hi u v n)))) :
    Tendsto (fun i => iteratedFDeriv ℝ n
      (fun t => coeff (f i).val a u v t - coeff η.val a u v t) (z i))
      atTop (𝓝 0) := by
  obtain ⟨i, hi'⟩ := hz.exists
  rw [centreZero η a K hc hi u v n ⟨z i, hi'⟩] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun _ => norm_nonneg _
  · exact hz.mono fun j hj => size_le (f j) (centred η a K hc hi u v n) hj

private lemma coeff_at (q : Y → Bil E) (a : Y) (u v : E) :
    coeff q a u v (chartAt E a a) = q a u v := by
  have ha := mem_chart_source E a
  have ht := (chartAt E a).map_source ha
  have he : (fun t : E => chartAt E a ((chartAt E a).symm t)) =ᶠ[𝓝 (chartAt E a a)]
      (id : E → E) := by
    filter_upwards [(chartAt E a).open_target.mem_nhds ht] with t h
    exact (chartAt E a).right_inv h
  have hd : chartD a (chartAt E a a) = ContinuousLinearMap.id ℝ E := by
    change fderiv ℝ (fun t : E => chartAt E ((chartAt E a).symm (chartAt E a a))
      ((chartAt E a).symm t)) (chartAt E a a) = _
    rw [(chartAt E a).left_inv ha]
    exact he.fderiv_eq.trans (by simp)
  change q ((chartAt E a).symm (chartAt E a a))
    (chartD a (chartAt E a a) u) (chartD a (chartAt E a a) v) = _
  rw [(chartAt E a).left_inv ha, hd] <;> rfl

/-- Singletons and derivative order zero separate tensor fields. -/
theorem probeInjective (w0 : Y → Bil E) :
    Function.Injective (fun q : ↥(H0 w0) => probeValue q.val) := by
  intro q η he
  apply Subtype.ext
  funext a
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  let z := chartAt E a a
  have hz : z ∈ (chartAt E a).target := (chartAt E a).map_source (mem_chart_source E a)
  have hi : ({z} : Set E) ⊆ (chartAt E a).target := singleton_subset_iff.mpr hz
  let p := centred η a {z} isCompact_singleton hi u v 0
  have hp : probeValue q.val p = 0 := (congrFun he p).trans
    (centreZero η a {z} isCompact_singleton hi u v 0 ⟨z, rfl⟩)
  have hl : ‖iteratedFDeriv ℝ 0
      (fun t => coeff q.val a u v t - coeff η.val a u v t) z‖ ≤ 0 :=
    (size_le q p (show z ∈ p.K from rfl)).trans hp.le
  have hd := norm_eq_zero.mp (le_antisymm hl (norm_nonneg _))
  have hv : iteratedFDeriv ℝ 0
      (fun t => coeff q.val a u v t - coeff η.val a u v t) z (0 : Fin 0 → E) = 0 :=
    congrArg (fun A : Jet E 0 => A 0) hd
  rw [iteratedFDeriv_zero_apply] at hv
  exact (coeff_at q.val a u v).symm.trans
    ((sub_eq_zero.mp hv).trans (coeff_at η.val a u v))

private lemma emptyValue (q η : ↥(H0 w0)) (p : Probe E Y) (he : p.K = ∅) :
    probeValue q.val p = probeValue η.val p := by
  rcases p with ⟨a, n, K, hc, hi, c, hs, u, v⟩
  change K = ∅ at he
  subst K
  simp [probeValue]

variable [FiniteDimensional ℝ E]

private lemma sizeLimit (η : ↥(H0 w0)) (f : ℕ → ↥(H0 w0)) (p : Probe E Y)
    (z : ℕ → E) (hzK : ∀ i, z i ∈ p.K) (x : E) (hx : x ∈ p.K)
    (hz : Tendsto z atTop (𝓝 x))
    (h : JetDecay x z (fun i t => coeff (f i).val p.a p.u p.v t -
      coeff η.val p.a p.u p.v t)) :
    Tendsto (fun i => size (f i) p (z i)) atTop (𝓝 (size η p x)) := by
  have hd : JetDecay x z (fun i t => err (f i) p t - err η p t) := by
    refine h.congr (Eventually.of_forall fun t i => ?_)
    unfold err
    abel
  have hc : Tendsto (fun i => iteratedFDeriv ℝ p.n (err η p) (z i)) atTop
      (𝓝 (iteratedFDeriv ℝ p.n (err η p) x)) :=
    (smoothJet (errSmooth η p hx).self_of_nhds p.n).continuousAt.tendsto.comp hz
  have ha := (hd.tendsto_jet hz p.n).add hc
  rw [zero_add] at ha
  have hl : Tendsto (fun i => iteratedFDeriv ℝ p.n (err (f i) p) (z i)) atTop
      (𝓝 (iteratedFDeriv ℝ p.n (err η p) x)) := by
    apply ha.congr'
    refine Eventually.of_forall fun i => ?_
    change iteratedFDeriv ℝ p.n (fun y => err (f i) p y - err η p y) (z i) +
      iteratedFDeriv ℝ p.n (err η p) (z i) = _
    rw [jetSub (errSmooth (f i) p (hzK i)) (errSmooth η p (hzK i)), sub_add_cancel]
  exact hl.norm

/-- Compactness converts the local moving-point calculation into
convergence of each defining smooth probe. -/
theorem probeLimit (η : ↥(H0 w0)) (f : ℕ → ↥(H0 w0)) (p : Probe E Y)
    (dec : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ z : ℕ → E,
      (∀ i, z i ∈ p.K) → ∀ x ∈ p.K, Tendsto z atTop (𝓝 x) →
      JetDecay x z (fun i t => coeff (f (φ i)).val p.a p.u p.v t -
        coeff η.val p.a p.u p.v t)) :
    Tendsto (fun i => probeValue (f i).val p) atTop (𝓝 (probeValue η.val p)) := by
  classical
  rcases Set.eq_empty_or_nonempty p.K with he | hn
  · exact tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => (emptyValue (f i) η p he).symm)
  obtain ⟨y, hy, hey, hmy⟩ := peak η p hn
  choose v hv hev hmv using fun i => peak (f i) p hn
  have lim (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (z : ℕ → E)
      (hzK : ∀ i, z i ∈ p.K) (x : E) (hx : x ∈ p.K) (hz : Tendsto z atTop (𝓝 x)) :
      Tendsto (fun i => size (f (φ i)) p (z i)) atTop (𝓝 (size η p x)) :=
    sizeLimit η (f ∘ φ) p z hzK x hx hz (dec φ hφ z hzK x hx hz)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  by_contra hbad
  have bad (n : ℕ) : ∃ m ≥ n,
      ¬ (dist (probeValue (f m).val p) (probeValue η.val p) < ε) := by
    by_contra h
    apply hbad
    refine ⟨n, ?_⟩
    intro m hm
    by_contra hd
    exact h ⟨m, hm, hd⟩
  choose φ hge hfar using bad
  have hφ : Tendsto φ atTop atTop := by
    refine Filter.tendsto_atTop.2 ?_
    intro n
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hm.trans (hge m)
  have hv' : ∀ i, (v ∘ φ) i ∈ p.K := fun i => hv (φ i)
  obtain ⟨x, hx, ψ, hψ, hsub⟩ := p.compact.tendsto_subseq hv'
  have hcomp := hφ.comp hψ.tendsto_atTop
  have hhigh := lim (φ ∘ ψ) hcomp ((v ∘ φ) ∘ ψ)
    (fun i => hv (φ (ψ i))) x hx hsub
  have hlow := lim (φ ∘ ψ) hcomp (fun _ => y) (fun _ => hy) y hy tendsto_const_nhds
  have hle : size η p y ≤ size η p x :=
    le_of_tendsto_of_tendsto hlow hhigh
      (Eventually.of_forall fun i => hmv (φ (ψ i)) y hy)
  have heq : probeValue η.val p = size η p x :=
    hey.trans (le_antisymm hle (hmy x hx))
  have ht : Tendsto (fun i => probeValue (f (φ (ψ i))).val p)
      atTop (𝓝 (probeValue η.val p)) := by
    rw [heq]
    exact hhigh.congr' (Eventually.of_forall fun i => (hev (φ (ψ i))).symm)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht ε hε
  exact hfar (ψ N) (hN N le_rfl)

end ComplexFiberBundle.Geometry.Mabuchi.KahlerTests

end
