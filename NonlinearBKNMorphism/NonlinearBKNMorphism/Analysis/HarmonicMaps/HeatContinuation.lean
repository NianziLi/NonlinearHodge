import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatRestartBound
import NonlinearBKNMorphism.Analysis.HarmonicMaps.EquivariantHeatUniqueness
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatMaximum

noncomputable section
open Filter Set
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatContinuation
open HeatFlow HeatFlow.Parabolic CompactRealFormMetricDescent LiftedSource
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

/-- Local predicates on paths are preserved by gluing increasing open time
intervals. A lower bound for the length of a restart is needed only on
each bounded range of times. No uniqueness between different runs is used. -/
theorem exhaustion {A : Type*} {P : (ℝ → A) → ℝ → Prop}
    (loc : ∀ {u v : ℝ → A} {r}, u =ᶠ[𝓝 r] v → P u r → P v r)
    (u₀ : ℝ → A) {b : ℝ} (hP : ∀ t ∈ Ioo 0 b, P u₀ t)
    (restart : ∀ R : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ (u : ℝ → A) (T : ℝ), b ≤ T → T ≤ R → EqOn u u₀ (Ioo 0 b) →
      (∀ t ∈ Ioo 0 T, P u t) →
      ∃ v : ℝ → A, EqOn v u (Ioo 0 T) ∧ ∀ t ∈ Ioo 0 (T+δ), P v t) :
    ∃ u : ℝ → A, EqOn u u₀ (Ioo 0 b) ∧ ∀ t : ℝ, 0 < t → P u t := by
  classical
  let W := {p : ℝ × (ℝ → A) // b ≤ p.1 ∧ EqOn p.2 u₀ (Ioo 0 b) ∧
    ∀ t ∈ Ioo 0 p.1, P p.2 t}
  let B : W → ℝ := fun w => w.val.1
  let U : W → ℝ → A := fun w => w.val.2
  let rel (i j : W) := B i ≤ B j ∧ EqOn (U j) (U i) (Ioo 0 (B i))
  have refl (i : W) : rel i i := ⟨le_rfl,fun _ _ => rfl⟩
  have trans {i j k : W} (a : rel i j) (c : rel j k) : rel i k :=
    ⟨a.1.trans c.1, fun t ht =>
      (c.2 (show t ∈ Ioo 0 (B j) from ⟨ht.1,ht.2.trans_le a.1⟩)).trans (a.2 ht)⟩
  have next (R : ℝ) (i : W) : ∃ j, rel i j ∧ R < B j := by
    by_contra! bad
    obtain ⟨δ,hδ,ex⟩ := restart R
    have steps (n : ℕ) : ∃ j, rel i j ∧ B i + n * δ ≤ B j := by
      induction n with
      | zero => exact ⟨i,refl i,by simp⟩
      | succ n ih =>
        obtain ⟨j,hj,hn⟩ := ih
        obtain ⟨v,hv,hPv⟩ := ex (U j) (B j) j.property.1 (bad j hj)
          j.property.2.1 j.property.2.2
        have hb' : b ≤ B j := j.property.1
        have h₀ : EqOn v u₀ (Ioo 0 b) := fun t ht =>
          (hv (show t ∈ Ioo 0 (B j) from ⟨ht.1,ht.2.trans_le hb'⟩)).trans
            (j.property.2.1 ht)
        let k : W := ⟨(B j + δ,v),by dsimp; linarith,h₀,hPv⟩
        have hjk : rel j k := ⟨show B j ≤ B j + δ by linarith,hv⟩
        refine ⟨k,trans hj hjk,?_⟩
        change B i + _ ≤ B j + δ
        push_cast
        linarith
    obtain ⟨n,hn⟩ := exists_nat_gt ((R - B i) / δ)
    obtain ⟨j,hj,h⟩ := steps n
    linarith [(div_lt_iff₀ hδ).mp hn,bad j hj]
  choose step hstep using next
  let start : W := ⟨(b,u₀),le_rfl,fun _ _ => rfl,hP⟩
  let seq : ℕ → W := Nat.rec start (fun n j => step n j)
  have follows {n m : ℕ} (h : n ≤ m) : rel (seq n) (seq m) := by
    induction h with
    | refl => exact refl _
    | @step k _ ih => exact trans ih (hstep k (seq k)).1
  have large (t : ℝ) : ∃ n : ℕ, t < B (seq n) := by
    obtain ⟨n,hn⟩ := exists_nat_gt t
    exact ⟨n+1,hn.trans (hstep n (seq n)).2⟩
  choose idx bound using large
  let u (t : ℝ) := U (seq (idx t)) t
  have agrees (n : ℕ) : EqOn u (U (seq n)) (Ioo 0 (B (seq n))) := by
    intro t ht
    rcases le_total n (idx t) with h | h
    · exact (follows h).2 ht
    · exact ((follows h).2 (show t ∈ Ioo 0 (B (seq (idx t))) from
        ⟨ht.1,bound t⟩)).symm
  refine ⟨u,agrees 0,?_⟩
  intro t ht
  have ht' : t ∈ Ioo 0 (B (seq (idx t))) := ⟨ht,bound t⟩
  exact loc ((agrees (idx t)).eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht')).symm
    ((seq (idx t)).property.2.2 t ht')

variable {D E Y F S Γ : Type*} [TopologicalSpace D] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,E) ∞ D] [IsManifold 𝓘(ℝ,F) ∞ Y]
    {g : D → Bil E} {h : Y → Bil F}
    {π : D → S} {L : Γ → D → D} {R : Γ → Y → Y}

structure Slice (D S Y : Type*) where
  map : D → Y
  energy : S → ℝ
  speed : S → ℝ

def Solves (g : D → Bil E) (h : Y → Bil F) (π : D → S)
    (L : Γ → D → D) (R : Γ → Y → Y)
    (w : ℝ → Slice D S Y) (I : Set ℝ) : Prop :=
  MetricHeatFlowOn g h (fun z => (w z.2).map z.1)
    (fun z => (w z.2).energy (π z.1)) (fun z => (w z.2).speed (π z.1)) I ∧
  ∀ t ∈ I, (∀ γ x, (w t).map (L γ x) = R γ ((w t).map x)) ∧
    ∀ y, 0 ≤ (w t).energy y ∧ 0 ≤ (w t).speed y

def Near (g : D → Bil E) (h : Y → Bil F) (π : D → S)
    (L : Γ → D → D) (R : Γ → Y → Y)
    (w : ℝ → Slice D S Y) (t : ℝ) : Prop :=
  ∃ (v : ℝ → Slice D S Y) (J : Set ℝ), IsOpen J ∧ t ∈ J ∧
    w =ᶠ[𝓝 t] v ∧ Solves g h π L R v J

theorem Solves.near {w : ℝ → Slice D S Y} {I : Set ℝ}
    (hw : Solves g h π L R w I) (ho : IsOpen I) :
    ∀ t ∈ I, Near g h π L R w t := fun _ ht => ⟨w,I,ho,ht,.rfl,hw⟩

theorem solves_of_near {w : ℝ → Slice D S Y} {I : Set ℝ}
    (hw : ∀ t ∈ I, Near g h π L R w t) : Solves g h π L R w I := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨x,t⟩ hxt
    obtain ⟨v,J,hJ,ht,he,hv⟩ := hw t hxt.2
    have hd := hv.1.smooth.contMDiffAt (x := (x,t))
      ((isOpen_univ.prod hJ).mem_nhds ⟨mem_univ _,ht⟩)
    refine (hd.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(continuous_snd.tendsto (x,t)).eventually he] with z hz
    rw [show w z.2 = v z.2 from hz]
  · intro x y z hz hy
    obtain ⟨v,J,hJ,ht,he,hv⟩ := hw _ hz.2
    have hx : z ∈ (chartAt E x).target ×ˢ J := ⟨hz.1,ht⟩
    have e : w z.2 = v z.2 := he.eq_of_nhds
    have hyp : (v z.2).map ((chartAt E x).symm z.1) ∈ (chartAt F y).source := by
      rw [← e]; exact hy
    let W (p : E × ℝ) := chartAt F y ((w p.2).map ((chartAt E x).symm p.1))
    let V (p : E × ℝ) := chartAt F y ((v p.2).map ((chartAt E x).symm p.1))
    have eq : W =ᶠ[𝓝 z] V := by
      filter_upwards [(continuous_snd.tendsto z).eventually he] with p hp
      simp only [W,V,show w p.2 = v p.2 from hp]
    obtain ⟨c,hc,heq,hE,hQ⟩ := hv.1.equation x y z hx hyp
    have eq₁ := eq.fderiv_eq (𝕜 := ℝ)
    have eq₂ := (eq.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
    refine ⟨c,hc,?_,?_,?_⟩
    · change fderiv ℝ W z (0,1) = ∑ i, covHess
        (productChristoffel (metricChristoffel (metricInChart g x)))
        (metricChristoffel (metricInChart h y)) W z (c i,0) (c i,0)
      simp only [covHess,eq₂,eq₁,eq.eq_of_nhds]
      exact heq
    · let D' := metricInChart h y
      change (w z.2).energy _ = ∑ i, D' (W z) (fderiv ℝ W z (c i,0)) (fderiv ℝ W z (c i,0))
      rw [e,eq₁,eq.eq_of_nhds]
      exact hE
    · change (w z.2).speed _ = velocitySquare (metricInChart h y) W z
      rw [velocitySquare,flowVelocity,e,eq₁,eq.eq_of_nhds]
      exact hQ
  · intro t ht
    obtain ⟨v,J,hJ,h,he,hv⟩ := hw t ht
    rw [he.eq_of_nhds]
    exact hv.2 t h

/-- If short-time solutions from slices of the given run have a uniform
lifespan on bounded times, and agree on overlaps, they yield a global flow.
Both the estimates and comparison needed to verify these hypotheses are
separate from this gluing argument. -/
theorem prolong {seed : ℝ → Slice D S Y} {b : ℝ}
    (bs : Solves g h π L R seed (Ioo 0 b))
    (advance : ∀ A : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ (w : ℝ → Slice D S Y) (T : ℝ), b ≤ T → T ≤ A →
        EqOn w seed (Ioo 0 b) → Solves g h π L R w (Ioo 0 T) →
        ∃ (s : ℝ) (v : ℝ → Slice D S Y), 0 < s ∧ s < T ∧
          Solves g h π L R v (Ioo s (T+δ)) ∧ EqOn v w (Ioo s T)) :
    ∃ w : ℝ → Slice D S Y, EqOn w seed (Ioo 0 b) ∧ Solves g h π L R w (Ioi 0) := by
  have loc : ∀ {u v : ℝ → Slice D S Y} {r}, u =ᶠ[𝓝 r] v →
      Near g h π L R u r → Near g h π L R v r := by
    rintro u v r e ⟨a,J,hJ,ht,he,ha⟩
    exact ⟨a,J,hJ,ht,e.symm.trans he,ha⟩
  suffices H : ∃ w, EqOn w seed (Ioo 0 b) ∧ ∀ t : ℝ, 0 < t → Near g h π L R w t by
    obtain ⟨w,he,hw⟩ := H
    exact ⟨w,he,solves_of_near hw⟩
  refine exhaustion (P := Near g h π L R) loc seed (bs.near isOpen_Ioo) ?_
  intro A
  obtain ⟨δ,hδ,h⟩ := advance A
  refine ⟨δ,hδ,?_⟩
  intro w T hb hT hseed hw
  obtain ⟨s,v,hs,hsT,hv,he⟩ := h w T hb hT hseed (solves_of_near hw)
  let u (t : ℝ) := if t < T then w t else v t
  have hu : EqOn u w (Ioo 0 T) := fun _ ht => ite_eq_left ht.2
  have hu' : EqOn u v (Ioo s (T+δ)) := by
    intro t ht
    by_cases ht' : t < T
    · exact (ite_eq_left ht' : u t = w t).trans (he (show t ∈ Ioo s T from ⟨ht.1,ht'⟩)).symm
    exact ite_eq_right ht'
  refine ⟨u,hu,?_⟩
  intro t ht
  by_cases ht' : t < T
  · have t₁ : t ∈ Ioo 0 T := ⟨ht.1,ht'⟩
    exact loc (hu.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds t₁)).symm (hw t t₁)
  have t₂ : t ∈ Ioo s (T+δ) := ⟨hsT.trans_le (le_of_not_gt ht'),ht.2⟩
  exact loc (hu'.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds t₂)).symm (hv.near isOpen_Ioo t t₂)

section Geometric
open NonlinearHodge.PaperGeometry.Suspension Hadamard.GeodesicallyComplete
universe u

variable {B : ComplexManifold.{u}} {X : Type u} [TopologicalSpace X] {p : X → B.carrier}
    [NormedSpace ℝ B.model] [IsScalarTower ℝ ℂ B.model] [CompactSpace B.carrier]
    {k : X → Bil B.model}
    [FiniteDimensional ℝ F] [T2Space Y] [SimplyConnectedSpace Y]
    {l : Γ → X → X} {r : Γ → Y → Y}
local instance continuationBaseDim : FiniteDimensional ℝ B.model := FiniteDimensional.trans ℝ ℂ B.model

theorem same_after (hp : IsCoveringMap p) (onto : Function.Surjective p)
    (tr : ∀ x y, p x = p y → ∃ γ, l γ x = y)
    (inv : ∀ γ u v, Hadamard.GeodesicallyComplete.D h (r γ u,r γ v) =
      Hadamard.GeodesicallyComplete.D h (u,v))
    (hc : Hadamard.GeodesicallyComplete h) (hn : Hadamard.NPC h)
    {s T T' : ℝ} {u v : ℝ → Slice X B.carrier Y}
    (hs : 0 < s)
    (hT' : T ≤ T')
    (cv : ContinuousOn (fun z : X × ℝ => (v z.2).map z.1) (univ ×ˢ Ico s T'))
    (h₀ : ∀ x, (v s).map x = (u s).map x) :
    letI : ChartedSpace B.model X := liftedChartedSpace (S := B) hp.isLocalHomeomorph
    letI := realManifold (S := B) hp
    IsSmoothRiemannianMetric B.model k →
    Solves k h p l r u (Ioo 0 T) → Solves k h p l r v (Ioo s T') →
    EqOn v u (Ioo s T) := by
  let : ChartedSpace B.model X := liftedChartedSpace (S := B) hp.isLocalHomeomorph
  let : IsManifold 𝓘(ℝ,B.model) ∞ X := realManifold (S := B) hp
  intro hk hu hv
  have hu' : Solves k h p l r u (Ioo s T) :=
    solves_of_near fun t ht => hu.near isOpen_Ioo t ⟨hs.trans ht.1,ht.2⟩
  have cu : ContinuousOn (fun z : X × ℝ => (u z.2).map z.1) (univ ×ˢ Ico s T) :=
    hu.1.smooth.continuousOn.mono fun _ hz => ⟨hz.1,hs.trans_le hz.2.1,hz.2.2⟩
  have hd : ∀ x y t, t ∈ Ioo s (min T T') → p x = p y →
      Hadamard.GeodesicallyComplete.D h ((u t).map x,(v t).map x) =
      Hadamard.GeodesicallyComplete.D h ((u t).map y,(v t).map y) := by
    intro x y t ht he
    obtain ⟨γ,rfl⟩ := tr x y he
    rw [(hu'.2 t ⟨ht.1,(lt_min_iff.mp ht.2).1⟩).1,
        (hv.2 t ⟨ht.1,(lt_min_iff.mp ht.2).2⟩).1,inv]
  have he := heatUniquenessOfDistance (S := B) hp onto hc hn cu cv
    (fun x => (h₀ x).symm) hd hk hu'.1 hv.1
  have hq := commonHeatDensities (S := B) (e := fun z => (u z.2).energy z.1)
    (q := fun z => (u z.2).speed z.1) (e' := fun z => (v z.2).energy z.1)
    (q' := fun z => (v z.2).speed z.1) hp onto he hk hu'.1 hv.1
  intro t ht
  have hm : t ∈ Ioo s (min T T') := by rw [min_eq_left hT']; exact ht
  have hm₁ : (v t).map = (u t).map := funext fun x => (he x t hm).symm
  have hm₂ : (v t).energy = (u t).energy := funext fun y => (hq y t hm).1.symm
  have hm₃ : (v t).speed = (u t).speed := funext fun y => (hq y t hm).2.symm
  change Slice.mk (v t).map (v t).energy (v t).speed =
    Slice.mk (u t).map (u t).energy (u t).speed
  rw [hm₁,hm₂,hm₃]

/-- A uniform restart theorem. One needs a local solver only for data that
are already realized by a smooth flow at an interior time. Its time of
existence may depend on a first-derivative, velocity and distance bound
but not on a uniform bound on all second derivatives of the data. -/
theorem global_of_uniform_restart
    (hp : IsCoveringMap p) (onto : Function.Surjective p)
    (tr : ∀ x y, p x = p y → ∃ γ, l γ x = y)
    (inv : ∀ γ u v, Hadamard.GeodesicallyComplete.D h (r γ u,r γ v) =
      Hadamard.GeodesicallyComplete.D h (u,v))
    (hc : Hadamard.GeodesicallyComplete h) (hn : Hadamard.NPC h)
    {seed : ℝ → Slice X B.carrier Y} {a b : ℝ} (ha : a ∈ Ioo 0 b) :
    letI : ChartedSpace B.model X := liftedChartedSpace (S := B) hp.isLocalHomeomorph
    letI := realManifold (S := B) hp
    IsSmoothRiemannianMetric B.model k →
    Solves k h p l r seed (Ioo 0 b) →
    (∀ M : ℝ, 0 ≤ M → ∃ ε : ℝ, 0 < ε ∧
      ∀ (w : ℝ → Slice X B.carrier Y) (T s s' : ℝ),
        Solves k h p l r w (Ioo 0 T) → s ∈ Ioo 0 T → s < s' → s' ≤ s+ε →
        (∀ y, (w s).energy y ≤ M ∧ (w s).speed y ≤ M) →
        (∀ x, distance h ((w s).map x) ((seed a).map x) ≤ M) →
        ∃ v : ℝ → Slice X B.carrier Y, Solves k h p l r v (Ioo s s') ∧
          ContinuousOn (fun z : X × ℝ => (v z.2).map z.1) (univ ×ˢ Ico s s') ∧
          ∀ x, (v s).map x = (w s).map x) →
    ∃ w : ℝ → Slice X B.carrier Y, EqOn w seed (Ioo 0 b) ∧ Solves k h p l r w (Ioi 0) := by
  let : ChartedSpace B.model X := liftedChartedSpace (S := B) hp.isLocalHomeomorph
  let : IsManifold 𝓘(ℝ,B.model) ∞ X := realManifold (S := B) hp
  intro hk hseed hlocal
  obtain ⟨he,hq⟩ := heatSliceContinuous (X := B) hp onto hk hn b
    (fun z => (seed z.2).map z.1) (fun z => (seed z.2).energy z.1)
    (fun z => (seed z.2).speed z.1) hseed.1 a ha
  apply prolong hseed
  intro A
  obtain ⟨M,hM,H⟩ := heatRestartBound (X := B) hp onto hk hn A a
    (seed a).map (seed a).energy (seed a).speed ha.1 he hq
  obtain ⟨ε,hε,hstep⟩ := hlocal M hM
  refine ⟨ε/2,half_pos hε,?_⟩
  intro w T hb hT hagree hw
  have hdata : w a = seed a := hagree ha
  have hB := H T (fun z => (w z.2).map z.1) (fun z => (w z.2).energy z.1)
    (fun z => (w z.2).speed z.1) hT hw.1
    (fun x => by rw [hdata]) (fun y => by rw [hdata]) (fun y => by rw [hdata])
  let s := max a (T - ε/2)
  have hs : a ≤ s := le_max_left _ _
  have hsT : s < T := max_lt (ha.2.trans_le hb) (by linarith)
  have hs₀ := ha.1.trans_le hs
  have hT' : T ≤ T + ε/2 := by linarith
  obtain ⟨hm,hf⟩ := hB s ⟨hs,hsT⟩
  obtain ⟨v,hv,hcv,hv₀⟩ := hstep w T s (T+ε/2) hw ⟨hs₀,hsT⟩ (hsT.trans_le hT')
    (by have : T - ε/2 ≤ s := le_max_right _ _; linarith) hm hf
  exact ⟨s,v,hs₀,hsT,hv,same_after (B := B) hp onto tr inv hc hn
    (u := w) (v := v) hs₀ hT' hcv hv₀ hk hw hv⟩

end Geometric

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatContinuation
end
