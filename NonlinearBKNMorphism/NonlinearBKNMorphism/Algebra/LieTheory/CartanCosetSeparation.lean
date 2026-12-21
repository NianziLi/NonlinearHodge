import NonlinearBKNMorphism.Algebra.LieTheory.CentralCompactImaginaryReturn
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-
Nonlinear harmonic metrics, Harmonic maps to (H₀,g_{L²}), proof of
Proposition 5.28, line 2219. This is the uniqueness step of the Cartan
coordinates used in the deformation retraction of G/K onto L/K.

We use the exponential graph and subgroup Lie algebra of `CentralCompactImaginaryReturn`. The
adjoint rigidity step is proved directly on the conjugation action by
the complex maximum modulus principle. Compact translates supply the
boundary bound. Reflection across the midpoint gives commutation of
the two exponential lines and centrality of their difference. The
final central imaginary return is exactly `CentralCompactImaginaryReturn`.
-/

noncomputable section

namespace NzLean.NonlinearHarmonicMetrics.CartanCosetSeparation

open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open Set Filter
open scoped Manifold ContDiff Topology

private lemma propagate {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    (P : A → Prop) {a : A} (ha : P a)
    (hs : ∀ x, ∀ᶠ y in 𝓝 x, P y ↔ P x) : ∀ x, P x := by
  let S := {x : A | P x}
  have yes (x : A) (h : P x) : x ∈ interior S :=
    mem_interior_iff_mem_nhds.mpr ((hs x).mono fun _ hy => hy.mpr h)
  have no (x : A) (h : ¬ P x) : x ∈ interior (Sᶜ) :=
    mem_interior_iff_mem_nhds.mpr ((hs x).mono fun _ hy => fun k => h (hy.mp k))
  have cover : (univ : Set A) ⊆ interior S ∪ interior (Sᶜ) := by
    intro x _
    by_cases h : P x
    · exact Or.inl (yes x h)
    · exact Or.inr (no x h)
  intro x
  by_contra hx
  have hc : IsPreconnected (univ : Set A) := isPreconnected_univ
  obtain ⟨y, _, hy, hy'⟩ := hc _ _ isOpen_interior isOpen_interior cover
    ⟨a, mem_univ _, yes a ha⟩ ⟨x, mem_univ _, no x hx⟩
  exact (interior_subset hy') (interior_subset hy)

private lemma allTimes (P : ℂ → Prop) (h : ∀ᶠ z in 𝓝 (0 : ℂ), P z)
    (ha : ∀ z w, P z → P w → P (z + w)) : ∀ z, P z := by
  refine propagate P h.self_of_nhds ?_
  intro z
  have h₁ : Tendsto (fun w : ℂ => w - z) (𝓝 z) (𝓝 0) := by
    have ht : ContinuousAt (fun w : ℂ => w - z) z :=
      continuousAt_id.sub continuousAt_const
    simpa [ContinuousAt] using ht
  have h₂ : Tendsto (fun w : ℂ => z - w) (𝓝 z) (𝓝 0) := by
    have ht : ContinuousAt (fun w : ℂ => z - w) z :=
      continuousAt_const.sub continuousAt_id
    simpa [ContinuousAt] using ht
  filter_upwards [h₁.eventually h, h₂.eventually h] with w hw hw'
  constructor
  · intro k
    simpa only [sub_add_cancel] using ha (z - w) w hw' k
  · intro k
    simpa only [sub_add_cancel] using ha (w - z) z hw k

private lemma allGroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G]
    (P : G → Prop) (h : ∀ᶠ x in 𝓝 (1 : G), P x)
    (hm : ∀ x y, P x → P y → P (x * y)) : ∀ x, P x := by
  refine propagate P h.self_of_nhds ?_
  intro x
  have h₁ : Tendsto (fun y : G => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
    have ht : ContinuousAt (fun y : G => x⁻¹ * y) x :=
      continuousAt_const.mul continuousAt_id
    simpa [ContinuousAt] using ht
  have h₂ : Tendsto (fun y : G => y⁻¹ * x) (𝓝 x) (𝓝 1) := by
    have ht : ContinuousAt (fun y : G => y⁻¹ * x) x :=
      continuousAt_id.inv.mul continuousAt_const
    simpa [ContinuousAt] using ht
  filter_upwards [h₁.eventually h, h₂.eventually h] with y hy hy'
  constructor
  · intro k
    simpa only [mul_inv_cancel_left] using hm y (y⁻¹ * x) k hy'
  · intro k
    simpa only [mul_inv_cancel_left] using hm x (x⁻¹ * y) k hy

private abbrev Times := ↥(Icc (0 : ℝ) 1)

private lemma timesCompact : CompactSpace Times :=
  isCompact_iff_compactSpace.mp
    (show IsCompact (Icc (0 : ℝ) 1) from isCompact_Icc)

private def vertical (t : ℝ) : ℂ := (t : ℂ) * Complex.I

private def middle : ℂ := vertical (1 / 2)

private def around (t : ℂ) : ℂ := middle + t / 2

private lemma vertical_im (t : ℝ) : (vertical t).im = t := by
  simp [vertical]

private lemma vertical_cont : Continuous vertical :=
  Complex.continuous_ofReal.mul continuous_const

private lemma middle_inside : middle.im ∈ Ioo (0 : ℝ) 1 := by
  unfold middle
  rw [vertical_im]
  constructor <;> norm_num

private lemma middle_closed : middle.im ∈ Icc (0 : ℝ) 1 :=
  ⟨middle_inside.1.le, middle_inside.2.le⟩

private lemma middle_flip : Complex.I - middle = middle := by
  have h : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
  unfold middle vertical
  rw [h]
  ring

private lemma around_sub (t : ℂ) :
    around t + -(Complex.I - around t) = t := by
  have h : Complex.I = middle + middle := sub_eq_iff_eq_add.mp middle_flip
  unfold around
  rw [h]
  ring

private lemma around_limit : Tendsto around (𝓝 0) (𝓝 middle) := by
  have h : ContinuousAt around (0 : ℂ) :=
    continuousAt_const.add (continuousAt_id.div_const (2 : ℂ))
  have h₀ : around 0 = middle := by simp [around]
  simpa only [ContinuousAt, h₀] using h

private lemma inside {z : ℂ} (h : z.im ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ w : ℂ in 𝓝 z, w.im ∈ Ioo (0 : ℝ) 1 :=
  (Complex.continuous_im.continuousAt (x := z)).eventually
    (isOpen_Ioo.eventually_mem h)

/- A horizontally invariant compact family has its maximum on a
boundary line. Choose a maximizer of least height. An interior maximum
would force local constancy and give a maximizer of smaller height. -/
private lemma stripMaximum {A : Type*} {V : Type*}
    [TopologicalSpace A] [CompactSpace A]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [StrictConvexSpace ℝ V]
    [CompleteSpace V]
    (H : A → ℂ → V)
    (hc : Continuous (fun p : A × Times => H p.1 (vertical p.2.val)))
    (hd : ∀ (a : A) (z : ℂ), z.im ∈ Ioo (0 : ℝ) 1 →
      DifferentiableAt ℂ (H a) z)
    (hm : ∀ (a : A) (z : ℂ), ∃ b, H a z = H b (vertical z.im))
    (a₀ : A)
    (hb : ∀ a, ‖H a 0‖ ≤ ‖H a₀ middle‖ ∧
      ‖H a Complex.I‖ ≤ ‖H a₀ middle‖) :
    ∀ᶠ z in 𝓝 middle, H a₀ z = H a₀ middle := by
  let hT : CompactSpace Times := timesCompact
  let N : A × Times → ℝ := fun p => ‖H p.1 (vertical p.2.val)‖
  have hN : Continuous N := hc.norm
  have hn : (univ : Set (A × Times)).Nonempty :=
    ⟨(a₀, ⟨0, le_rfl, zero_le_one⟩), mem_univ _⟩
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn hn hN.continuousOn
  have hs : IsCompact {q | N q = N p} :=
    (isClosed_eq hN continuous_const).isCompact
  have hv : Continuous (fun q : A × Times => q.2.val) :=
    continuous_subtype_val.comp continuous_snd
  obtain ⟨q, hq, least⟩ := hs.exists_isMinOn ⟨p, rfl⟩ hv.continuousOn
  change N q = N p at hq
  have upper (a : A) (z : ℂ) (hz : z.im ∈ Icc (0 : ℝ) 1) :
      ‖H a z‖ ≤ N q := by
    obtain ⟨b, he⟩ := hm a z
    rw [he, hq]
    exact hp (mem_univ ((b, ⟨z.im, hz⟩) : A × Times))
  have peak (a : A) (z : ℂ) (hz : z.im ∈ Ioo (0 : ℝ) 1)
      (he : N q ≤ ‖H a z‖) : ∀ᶠ w in 𝓝 z, H a w = H a z := by
    have h₁ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (H a) w :=
      (inside hz).mono fun w hw => hd a w hw
    have h₂ : IsLocalMax (norm ∘ H a) z :=
      (inside hz).mono fun w hw => (upper a w ⟨hw.1.le, hw.2.le⟩).trans he
    exact Complex.eventually_eq_of_isLocalMax_norm h₁ h₂
  have bound : N q ≤ ‖H a₀ middle‖ := by
    let t := q.2.val
    have ht : t ∈ Icc (0 : ℝ) 1 := q.2.property
    change ‖H q.1 (vertical t)‖ ≤ _
    rcases eq_or_lt_of_le ht.1 with h₀ | h₀
    · rw [← h₀]
      simpa [vertical] using (hb q.1).1
    rcases eq_or_lt_of_le ht.2 with h₁ | h₁
    · rw [h₁]
      simpa [vertical] using (hb q.1).2
    have hi : (vertical t).im ∈ Ioo (0 : ℝ) 1 := by
      rw [vertical_im]
      exact ⟨h₀, h₁⟩
    have hl := peak q.1 (vertical t) hi le_rfl
    have hr : ∀ᶠ s in 𝓝 t, H q.1 (vertical s) = H q.1 (vertical t) :=
      (vertical_cont.continuousAt (x := t)).eventually hl
    have he : ∀ᶠ s in 𝓝[<] t, H q.1 (vertical s) = H q.1 (vertical t) :=
      hr.filter_mono nhdsWithin_le_nhds
    have hpos : ∀ᶠ s in 𝓝[<] t, 0 < s :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h₀)
    have hlt : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
    obtain ⟨s, hse, hsp, hst⟩ := (he.and (hpos.and hlt)).exists
    let b : A × Times := (q.1, ⟨s, hsp.le, (hst.trans h₁).le⟩)
    have hbm : b ∈ {r | N r = N p} :=
      (congrArg (fun v : V => ‖v‖) hse).trans hq
    exact (hst.not_ge (least hbm)).elim
  exact peak a₀ middle middle_inside bound

section Lines

variable {G : Type*} [Group G]

private lemma lineZero (c : ℂ →+ Additive G) : evalLine c 0 = 1 :=
  congrArg (fun x : Additive G => x.toMul) (map_zero c)

private lemma lineAdd (c : ℂ →+ Additive G) (z w : ℂ) :
    evalLine c (z + w) = evalLine c z * evalLine c w :=
  congrArg (fun x : Additive G => x.toMul) (map_add c z w)

private lemma lineNeg (c : ℂ →+ Additive G) (z : ℂ) :
    evalLine c (-z) = (evalLine c z)⁻¹ :=
  congrArg (fun x : Additive G => x.toMul) (map_neg c z)

private lemma lineComm (c : ℂ →+ Additive G) (z w : ℂ) :
    Commute (evalLine c z) (evalLine c w) := by
  show evalLine c z * evalLine c w = evalLine c w * evalLine c z
  rw [← lineAdd, ← lineAdd, add_comm z w]

private lemma lineCommAll (c : ℂ →+ Additive G) (g : G)
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), Commute g (evalLine c z)) :
    ∀ z, Commute g (evalLine c z) := by
  refine allTimes (fun z => Commute g (evalLine c z)) h ?_
  intro z w hz hw
  rw [lineAdd]
  exact hz.mul_right hw

private def speed (c : ℂ →+ Additive G) (a : ℂ) : ℂ →+ Additive G where
  toFun z := c (z * a)
  map_zero' := by rw [zero_mul, map_zero]
  map_add' z w := by rw [add_mul, map_add]

private def gap (c d : ℂ →+ Additive G) (z : ℂ) : G :=
  (evalLine d z)⁻¹ * evalLine c z

private def reflected (f : ℂ → G) (z : ℂ) : G :=
  f z * (f (Complex.I - z))⁻¹

private def family (L : Subgroup G) (f : ℂ → G) (a : L × L × L) (z : ℂ) : G :=
  (a.1 : G) * f z * (a.2.1 : G) * (f (Complex.I - z))⁻¹ * (a.2.2 : G)

/- Real translations can be absorbed into the three compact factors,
even before the two lines are known to commute. -/
private lemma familyCover (L : Subgroup G) (c d : ℂ →+ Additive G)
    (hc : ∀ t : ℝ, evalLine c (t : ℂ) ∈ L)
    (hd : ∀ t : ℝ, evalLine d (t : ℂ) ∈ L)
    (a : L × L × L) (z : ℂ) :
    ∃ b, family L (gap c d) a z = family L (gap c d) b (vertical z.im) := by
  let t : ℂ := (z.re : ℂ)
  let v := vertical z.im
  have hz : z = v + t := by
    rw [add_comm]
    exact (Complex.re_add_im z).symm
  have shift (u w : ℂ) : gap c d (u + w) =
      (evalLine d w)⁻¹ * gap c d u * evalLine c w := by
    unfold gap
    rw [lineAdd, lineAdd, mul_inv_rev]
    simp only [mul_assoc]
  have hct : evalLine c t ∈ L := hc z.re
  have hdt : (evalLine d t)⁻¹ ∈ L := L.inv_mem (hd z.re)
  let l : L := ⟨(a.1 : G) * (evalLine d t)⁻¹, L.mul_mem a.1.property hdt⟩
  let k : L := ⟨evalLine c t * (a.2.1 : G) * evalLine c t,
    L.mul_mem (L.mul_mem hct a.2.1.property) hct⟩
  let r : L := ⟨(evalLine d t)⁻¹ * (a.2.2 : G), L.mul_mem hdt a.2.2.property⟩
  refine ⟨(l, k, r), ?_⟩
  change (a.1 : G) * gap c d z * (a.2.1 : G) *
      (gap c d (Complex.I - z))⁻¹ * (a.2.2 : G) =
    ((a.1 : G) * (evalLine d t)⁻¹) * gap c d v *
      (evalLine c t * (a.2.1 : G) * evalLine c t) *
      (gap c d (Complex.I - v))⁻¹ * ((evalLine d t)⁻¹ * (a.2.2 : G))
  rw [hz, show Complex.I - (v + t) = (Complex.I - v) + -t by ring,
    shift v t, shift (Complex.I - v) (-t), lineNeg, lineNeg]
  simp only [mul_inv_rev, inv_inv, mul_assoc]

private lemma foldCancel (c d : ℂ →+ Additive G) (z : ℂ) :
    evalLine d z * reflected (gap c d) z * (evalLine d (Complex.I - z))⁻¹ =
      evalLine c (z + -(Complex.I - z)) := by
  rw [lineAdd, lineNeg]
  unfold reflected gap
  simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left,
    mul_inv_cancel, mul_one]

private lemma commutingLines (c d : ℂ →+ Additive G)
    (h : ∀ g : G, ∀ᶠ z in 𝓝 middle, Commute g (reflected (gap c d) z)) :
    ∀ w t, Commute (evalLine d w) (evalLine c t) := by
  intro w
  apply lineCommAll
  filter_upwards [around_limit.eventually (h (evalLine d w))] with t ht
  have hh := ((lineComm d w (around t)).mul_right ht).mul_right
    (lineComm d w (Complex.I - around t)).inv_right
  rw [foldCancel, around_sub] at hh
  exact hh

private def differenceLine (c d : ℂ →+ Additive G)
    (h : ∀ w t, Commute (evalLine d w) (evalLine c t)) : ℂ →+ Additive G where
  toFun z := Additive.ofMul (gap c d z)
  map_zero' := by
    change gap c d 0 = 1
    simp [gap, lineZero]
  map_add' z w := by
    change gap c d (z + w) = gap c d z * gap c d w
    unfold gap
    rw [show evalLine d (z + w) = evalLine d w * evalLine d z by
          rw [add_comm, lineAdd], lineAdd, mul_inv_rev]
    simp only [mul_assoc]
    rw [← mul_assoc (evalLine d w)⁻¹, (h w z).inv_left.eq,
      mul_assoc (evalLine c z)]

private lemma centralDifference (c d : ℂ →+ Additive G)
    (hc : ∀ w t, Commute (evalLine d w) (evalLine c t))
    (h : ∀ g : G, ∀ᶠ z in 𝓝 middle, Commute g (reflected (gap c d) z)) :
    ∀ g z, Commute g (evalLine (differenceLine c d hc) z) := by
  let e := differenceLine c d hc
  intro g
  apply lineCommAll
  filter_upwards [around_limit.eventually (h g)] with t ht
  change Commute g (evalLine e (around t) *
    (evalLine e (Complex.I - around t))⁻¹) at ht
  rw [← lineNeg, ← lineAdd, around_sub] at ht
  exact ht

private lemma commuteOfTranslate (l w g : G)
    (h : conjBy (l * w) g = conjBy l g) : Commute g w := by
  have hc : l * (w * g * w⁻¹) * l⁻¹ = l * g * l⁻¹ := by
    simpa only [conjBy, mul_inv_rev, mul_assoc] using h
  have he : w * g * w⁻¹ = g := mul_left_cancel (mul_right_cancel hc)
  have hr := congrArg (fun u : G => u * w) he
  show g * w = w * g
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hr.symm

end Lines

private lemma continuousThrough {A : Type*} {B : Type*} {C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (f : A → B) (g : B → C) (hf : Continuous f)
    (hg : ∀ a, ContinuousAt g (f a)) :
    Continuous (fun a => g (f a)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  exact (hg a).comp (hf.continuousAt (x := a))

section Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/- The tube lemma gives one neighborhood of the identity that works
simultaneously for all conjugations in the compact family. -/
private lemma smallConjugates {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (k : A → G) (hk : Continuous k) {U : Set G} (ho : IsOpen U) (hu : (1 : G) ∈ U) :
    ∀ᶠ x in 𝓝 (1 : G), ∀ a, conjBy (k a) x ∈ U := by
  let F : A × G → G := fun p => conjBy (k p.1) p.2
  have hc : Continuous F :=
    ((hk.comp continuous_fst).mul continuous_snd).mul (hk.comp continuous_fst).inv
  have hs : (univ : Set A) ×ˢ ({1} : Set G) ⊆ F ⁻¹' U := by
    rintro ⟨a, x⟩ hx
    have he : x = (1 : G) := hx.2
    subst x
    change conjBy (k a) 1 ∈ U
    simpa [conjBy] using hu
  obtain ⟨u, v, _, hv, hau, hv₁, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (ho.preimage hc) hs
  have h₁ : (1 : G) ∈ v := hv₁ (Set.mem_singleton_iff.mpr rfl)
  filter_upwards [hv.mem_nhds h₁] with x hx
  intro a
  have hmem : (a, x) ∈ u ×ˢ v := ⟨hau (mem_univ a), hx⟩
  exact huv hmem

private lemma familyContinuous (L : Subgroup G) {f : ℂ → G} (hf : Continuous f) :
    Continuous (fun p : (L × L × L) × Times =>
      family L f p.1 (vertical p.2.val)) := by
  have h₁ : Continuous (fun p : (L × L × L) × Times => (p.1.1 : G)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have h₂ : Continuous (fun p : (L × L × L) × Times => (p.1.2.1 : G)) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
  have h₃ : Continuous (fun p : (L × L × L) × Times => (p.1.2.2 : G)) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
  have hv : Continuous (fun p : (L × L × L) × Times => vertical p.2.val) :=
    vertical_cont.comp (continuous_subtype_val.comp continuous_snd)
  have hr : Continuous (fun p : (L × L × L) × Times =>
      Complex.I - vertical p.2.val) := continuous_const.sub hv
  exact ((((h₁.mul (hf.comp hv)).mul h₂).mul (hf.comp hr).inv).mul h₃)

end Topology

private abbrev Coordinates (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  EuclideanSpace ℂ (Fin (Module.finrank ℂ E))

section Differential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]

private lemma mulMaps {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    (hm : HolMul E G) {a b : M → G}
    (ha : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,E) a)
    (hb : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,E) b) :
    MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,E) (fun z => a z * b z) := by
  have hp : MDifferentiable 𝓘(ℂ,V) ((𝓘(ℂ,E)).prod (𝓘(ℂ,E)))
      (fun z => (a z, b z)) := fun z => (ha z).prodMk (hb z)
  unfold HolMul at hm
  exact hm.comp hp

private lemma chain {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace F N]
    {f : ℂ → M} {g : M → N} (x : ℂ)
    (hf : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,E) f x)
    (hg : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) g (f x)) :
    chartD ℂ F (g ∘ f) x 1 = chartD E F g (f x) (chartD ℂ E f x 1) := by
  unfold chartD
  rw [mfderiv_comp x hg hf]
  rfl

private lemma modelSlope (f : ℂ → E) (z : ℂ) :
    chartD ℂ E f z 1 = fderiv ℂ f z 1 := by
  unfold chartD
  rw [mfderiv_eq_fderiv] <;> rfl

private lemma scalarSlope {f : ℂ → ℂ} {a z : ℂ} (h : HasDerivAt f a z) :
    chartD ℂ ℂ f z 1 = a := by
  unfold chartD
  rw [mfderiv_eq_fderiv]
  exact h.deriv

private lemma speedGen {X : E} {c : ℂ →+ Additive G}
    (hc : Generates E G X c) (a : ℂ) :
    Generates E G (a • X) (speed c a) := by
  let s : ℂ → ℂ := fun z => z * a
  have hd (z : ℂ) : HasDerivAt s a z := by
    simpa only [one_mul] using (hasDerivAt_id' z).mul_const a
  have hs : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) s := fun z =>
    mdifferentiableAt_iff_differentiableAt.mpr (hd z).differentiableAt
  refine ⟨hc.1.comp hs, ?_⟩
  change chartD ℂ E (evalLine c ∘ s) 0 1 = a • X
  have h₀ : s 0 = 0 := zero_mul _
  rw [chain 0 (hs 0) (hc.1 _), h₀, scalarSlope (hd 0)]
  simpa only [smul_eq_mul, mul_one, hc.2] using
    (chartD ℂ E (evalLine c) 0).map_smul a (1 : ℂ)

private lemma reverseGen {X : E} {c : ℂ →+ Additive G}
    (hc : Generates E G X c) :
    MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) (fun z => evalLine c (-z)) ∧
      chartD ℂ E (fun z => evalLine c (-z)) 0 1 = -X := by
  have he : evalLine (speed c (-1)) = fun z => evalLine c (-z) := by
    funext z
    change evalLine c (z * (-1)) = _
    rw [mul_neg_one]
  have h := speedGen hc (-1)
  unfold Generates at h
  rw [he, neg_one_smul] at h
  exact h

private lemma graphAt {X : E} {c : ℂ →+ Additive G}
    (hc : Generates E G X c) (a : ℂ) :
    ExpGraph E G (a • X) (evalLine c a) := by
  refine ⟨speed c a, speedGen hc a, ?_⟩
  change evalLine c (1 * a) = evalLine c a
  rw [one_mul]

/- The differential of multiplication at (1,1) is addition. Split
the tangent vector in the product into its two coordinate vectors. -/
private lemma unitMulD (hm : HolMul E G) {a b : ℂ → G}
    (ha : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) a)
    (hb : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) b)
    (ha₀ : a 0 = 1) (hb₀ : b 0 = 1) :
    chartD ℂ E (fun z => a z * b z) 0 1 =
      chartD ℂ E a 0 1 + chartD ℂ E b 0 1 := by
  let m : G × G → G := fun p => p.1 * p.2
  let D (p : G × G) : (E × E) →L[ℂ] E :=
    mfderiv ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) m p
  have aux (u v : ℂ → G)
      (hu : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) u)
      (hv : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) v)
      (hu₀ : u 0 = 1) (hv₀ : v 0 = 1) :
      chartD ℂ E (fun z => u z * v z) 0 1 =
        D (1, 1) (chartD ℂ E u 0 1, chartD ℂ E v 0 1) := by
    have hm' : MDifferentiableAt ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E)
        m (u 0, v 0) := hm _
    have hp := (hu 0).hasMFDerivAt.prodMk (hv 0).hasMFDerivAt
    change chartD ℂ E (m ∘ (fun z => (u z, v z))) 0 1 = _
    unfold chartD
    rw [mfderiv_comp 0 hm' ((hu 0).prodMk (hv 0)), hp.mfderiv]
    change D (u 0, v 0) (chartD ℂ E u 0 1, chartD ℂ E v 0 1) = _
    rw [hu₀, hv₀] <;> rfl
  let k : ℂ → G := fun _ => 1
  have hk : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) k := mdifferentiable_const
  have hk₀ : chartD ℂ E k 0 1 = 0 := by
    unfold chartD k
    rw [mfderiv_const] <;> rfl
  have hl := aux a k ha hk ha₀ rfl
  have hr := aux k b hk hb rfl hb₀
  rw [hk₀] at hl hr
  simp only [k, mul_one, one_mul] at hl hr
  rw [aux a b ha hb ha₀ hb₀]
  have split : (chartD ℂ E a 0 1, chartD ℂ E b 0 1) =
      (chartD ℂ E a 0 1, (0 : E)) + ((0 : E), chartD ℂ E b 0 1) := by
    apply Prod.ext <;> simp
  rw [split, map_add, ← hl, ← hr]

private lemma differenceGen {X Y : E} {c d : ℂ →+ Additive G}
    (hm : HolMul E G) (hc : Generates E G X c) (hd : Generates E G Y d)
    (h : ∀ w t, Commute (evalLine d w) (evalLine c t)) :
    Generates E G (X - Y) (differenceLine c d h) := by
  have he : evalLine (differenceLine c d h) =
      fun z => evalLine d (-z) * evalLine c z := by
    funext z
    change (evalLine d z)⁻¹ * evalLine c z = evalLine d (-z) * evalLine c z
    rw [lineNeg]
  have hn := reverseGen hd
  unfold Generates
  rw [he]
  refine ⟨mulMaps hm hn.1 hc.1, ?_⟩
  rw [unitMulD hm hn.1 hc.1 (by rw [neg_zero, lineZero]) (lineZero c),
    hn.2, hc.2, sub_eq_add_neg, add_comm]

private lemma centralOfLine {Z : E} {c : ℂ →+ Additive G}
    (hm : HolMul E G) (hc : Generates E G Z c)
    (h : ∀ g z, Commute g (evalLine c z)) : Z ∈ centralLie E G := by
  intro g
  let r : G → G := fun x => x * g
  let l : G → G := fun x => g * x
  have hr : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) r :=
    mulMaps hm mdifferentiable_id mdifferentiable_const
  have hl : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) l :=
    mulMaps hm mdifferentiable_const mdifferentiable_id
  have he : r ∘ evalLine c = l ∘ evalLine c :=
    funext fun z => (h g z).eq.symm
  calc
    chartD E E r 1 Z = chartD ℂ E (r ∘ evalLine c) 0 1 := by
      rw [chain 0 (hc.1 0) (hr _), lineZero, hc.2]
    _ = chartD ℂ E (l ∘ evalLine c) 0 1 := by rw [he]
    _ = chartD E E l 1 Z := by
      rw [chain 0 (hc.1 0) (hl _), lineZero, hc.2]

/- Choose the compact translate attaining the maximum of the coordinate
norm on L. This translate makes the midpoint a maximum on the strip. -/
private lemma compactChartPeak
    {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [StrictConvexSpace ℝ V] [CompleteSpace V]
    (L : Subgroup G) [CompactSpace L]
    (B : A → ℂ → G) (p : ℂ → G) (F : G → V)
    (hd : ∀ a, MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) (B a))
    (hc : Continuous (fun q : A × Times => B q.1 (vertical q.2.val)))
    (hmove : ∀ (a : A) (z : ℂ), ∃ b, B a z = B b (vertical z.im))
    (hend : ∀ a, B a 0 ∈ L ∧ B a Complex.I ∈ L)
    (hp : p middle = 1)
    (hfill : ∀ l : L, ∃ b, ∀ z, B b z = (l : G) * p z)
    (hF : ∀ (a : A) (z : ℂ), z.im ∈ Icc (0 : ℝ) 1 →
      MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,V) F (B a z)) :
    ∃ (l : L) (b : A), (∀ z, B b z = (l : G) * p z) ∧
      ∀ᶠ z in 𝓝 middle, F (B b z) = F (B b middle) := by
  have hlc : Continuous (fun l : L => F (l : G)) := by
    refine continuousThrough (fun l : L => (l : G)) F continuous_subtype_val ?_
    intro l
    obtain ⟨a, ha⟩ := hfill l
    have hu := (hF a middle middle_closed).continuousAt
    rw [ha middle, hp, mul_one] at hu
    exact hu
  let N : L → ℝ := fun l => ‖F (l : G)‖
  have hN : Continuous N := hlc.norm
  obtain ⟨l, _, hl⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set L).Nonempty from ⟨1, mem_univ _⟩) hN.continuousOn
  obtain ⟨b, hb⟩ := hfill l
  have hbm : B b middle = (l : G) := by rw [hb, hp, mul_one]
  let H : A → ℂ → V := fun a z => F (B a z)
  have hC : Continuous (fun q : A × Times => H q.1 (vertical q.2.val)) := by
    refine continuousThrough (fun q : A × Times => B q.1 (vertical q.2.val)) F hc ?_
    intro q
    have hz : (vertical q.2.val).im ∈ Icc (0 : ℝ) 1 := by
      rw [vertical_im]
      exact q.2.property
    exact (hF q.1 (vertical q.2.val) hz).continuousAt
  have hD (a : A) (z : ℂ) (hz : z.im ∈ Ioo (0 : ℝ) 1) :
      DifferentiableAt ℂ (H a) z := by
    have hh : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,V) (F ∘ B a) z :=
      (hF a z ⟨hz.1.le, hz.2.le⟩).comp z (hd a z)
    exact mdifferentiableAt_iff_differentiableAt.mp hh
  have hM (a : A) (z : ℂ) : ∃ u, H a z = H u (vertical z.im) := by
    obtain ⟨u, hu⟩ := hmove a z
    exact ⟨u, congrArg F hu⟩
  have hmax (x : G) (hx : x ∈ L) : ‖F x‖ ≤ ‖H b middle‖ := by
    change ‖F x‖ ≤ ‖F (B b middle)‖
    rw [hbm]
    change N ⟨x, hx⟩ ≤ N l
    exact hl (mem_univ (⟨x, hx⟩ : L))
  refine ⟨l, b, hb, ?_⟩
  exact stripMaximum H hC hD hM b (fun a =>
    ⟨hmax _ (hend a).1, hmax _ (hend a).2⟩)

variable [IsManifold 𝓘(ℂ,E) ∞ G]

omit [Group G] in
private lemma chartRegular {p x : G} (hx : x ∈ (chartAt E p).source) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) (chartAt E p) x := by
  have hx' : (chartAt E p) x ∈ (chartAt E (0 : E)).source := mem_univ _
  have hI : Set.range (𝓘(ℂ,E)) = univ := ModelWithCorners.Boundaryless.range_eq_univ
  rw [mdifferentiableAt_iff_of_mem_source hx hx', hI, differentiableWithinAt_univ]
  let e := chartAt E p
  refine ⟨e.continuousAt hx, ?_⟩
  have he : (e ∘ e.symm) =ᶠ[𝓝 (e x)] (id : E → E) :=
    (e.open_target.eventually_mem (e.map_source hx)).mono fun y hy => e.right_inv hy
  have hd : DifferentiableAt ℂ (id : E → E) (e x) := differentiableAt_id
  exact hd.congr_of_eventuallyEq he

omit [Group G] in
private lemma flatCurve {w : ℂ → G}
    (hw : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) w)
    (hz : ∀ z, chartD ℂ E w z 1 = 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), w z = w 0 := by
  let e := chartAt E (w 0)
  have h₀ : w 0 ∈ e.source := mem_chart_source E (w 0)
  have he : {z | w z ∈ e.source} ∈ 𝓝 (0 : ℂ) :=
    (hw 0).continuousAt.eventually (e.open_source.eventually_mem h₀)
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp he
  let f := e ∘ w
  have hd (z : ℂ) (h : z ∈ Metric.ball (0 : ℂ) r) :
      HasFDerivAt f (0 : ℂ →L[ℝ] E) z := by
    have hc : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e (w z) :=
      chartRegular (hs h)
    have hf : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,E) f z := hc.comp z (hw z)
    have h₁ : chartD ℂ E f z 1 = 0 := by
      unfold f
      rw [chain z (hw z) hc, hz, map_zero]
    have h₂ : fderiv ℂ f z 1 = 0 := (modelSlope f z).symm.trans h₁
    have hzero : fderiv ℂ f z = 0 := by
      apply ContinuousLinearMap.ext
      intro u
      change fderiv ℂ f z u = 0
      simpa only [smul_eq_mul, mul_one, h₂, smul_zero] using
        (fderiv ℂ f z).map_smul u (1 : ℂ)
    have hcomplex : HasFDerivAt f (0 : ℂ →L[ℂ] E) z := by
      rw [← hzero]
      exact (mdifferentiableAt_iff_differentiableAt.mp hf).hasFDerivAt
    exact hcomplex.restrictScalars ℝ
  have bound : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖fderiv ℝ f z‖ ≤ (0 : ℝ) := by
    intro z h
    rw [(hd z h).fderiv, norm_zero]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z h
  apply e.injOn (hs h) h₀
  have hn := (convex_ball (0 : ℂ) r).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hd x hx).differentiableAt) bound (Metric.mem_ball_self hr) h
  have hn' : ‖f z - f 0‖ ≤ 0 := by simpa only [zero_mul] using hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn' (norm_nonneg _)))

/- A holomorphic one-parameter subgroup is determined by its tangent.
The derivative of c(z)d(-z) vanishes at zero and, by translations,
at every point. This identifies arbitrary witnesses of ExpGraph. -/
private lemma sameLine {X : E} {c d : ℂ →+ Additive G}
    (hm : HolMul E G) (hc : Generates E G X c) (hd : Generates E G X d) :
    evalLine c = evalLine d := by
  let w : ℂ → G := fun z => evalLine c z * evalLine d (-z)
  have hn := reverseGen hd
  have hw : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) w := mulMaps hm hc.1 hn.1
  have hw₀ : chartD ℂ E w 0 1 = 0 := by
    unfold w
    rw [unitMulD hm hc.1 hn.1 (lineZero c) (by rw [neg_zero, lineZero]),
      hc.2, hn.2, add_neg_cancel]
  have hwz (z : ℂ) : chartD ℂ E w z 1 = 0 := by
    let tr : ℂ → ℂ := fun u => z + u
    let b : G → G := fun x => evalLine c z * x * evalLine d (-z)
    have hb : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) b :=
      mulMaps hm (mulMaps hm mdifferentiable_const mdifferentiable_id)
        mdifferentiable_const
    have htr : HasDerivAt tr 1 0 := (hasDerivAt_id' (0 : ℂ)).const_add z
    have ht : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) tr 0 :=
      mdifferentiableAt_iff_differentiableAt.mpr htr.differentiableAt
    have he : w ∘ tr = b ∘ w := by
      funext u
      change evalLine c (z + u) * evalLine d (-(z + u)) =
        evalLine c z * (evalLine c u * evalLine d (-u)) * evalLine d (-z)
      rw [lineAdd, show -(z + u) = -u + -z by ring, lineAdd]
      simp only [mul_assoc]
    have hzero : chartD ℂ E (w ∘ tr) 0 1 = 0 := by
      rw [he, chain 0 (hw 0) (hb _), hw₀, map_zero]
    have ht₀ : tr 0 = z := add_zero z
    rw [chain 0 ht (hw _), ht₀, scalarSlope htr] at hzero
    exact hzero
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), evalLine c z = evalLine d z := by
    filter_upwards [flatCurve hw hwz] with z h
    change evalLine c z * evalLine d (-z) = evalLine c 0 * evalLine d (-0) at h
    rw [neg_zero, lineZero, lineZero, mul_one, lineNeg] at h
    exact mul_inv_eq_one.mp h
  apply funext
  refine allTimes (fun z => evalLine c z = evalLine d z) hnear ?_
  intro z u hz hu
  rw [lineAdd, lineAdd, hz, hu]

private lemma graphTime {X : E} {c : ℂ →+ Additive G} {g : G}
    (hm : HolMul E G) (hc : Generates E G X c) (a : ℂ)
    (h : ExpGraph E G (a • X) g) : evalLine c a = g := by
  obtain ⟨d, hd, hg⟩ := h
  have he := congrFun (sameLine hm (speedGen hc a) hd) 1
  change evalLine c (1 * a) = evalLine d 1 at he
  rw [one_mul] at he
  exact he.trans hg

variable [FiniteDimensional ℂ E]

private lemma euclideanChart :
    ∃ (U : Set G) (J : G → Coordinates E), IsOpen U ∧ (1 : G) ∈ U ∧
      InjOn J U ∧ ∀ x ∈ U, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Coordinates E) J x := by
  let e := chartAt E (1 : G)
  let b : E ≃L[ℂ] Coordinates E :=
    ((Module.finBasis ℂ E).equiv (Module.finBasis ℂ (Coordinates E))
      (finCongr (by simp [Coordinates]))).toContinuousLinearEquiv
  refine ⟨e.source, fun x => b (e x), e.open_source, mem_chart_source E _, ?_, ?_⟩
  · intro x hx y hy h
    exact e.injOn hx hy (b.injective h)
  · intro x hx
    have he : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e x := chartRegular hx
    have hb : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Coordinates E) b (e x) :=
      mdifferentiableAt_iff_differentiableAt.mpr (b.toContinuousLinearMap.differentiable _)
    exact hb.comp x he

/- Compactness keeps all the conjugates of a sufficiently small element
inside a single chart. Injectivity of that chart converts the maximum
principle into commutation in the original group. -/
private lemma conjugationPeak [IsTopologicalGroup G]
    {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (hm : HolMul E G)
    (hi : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (fun x : G => x⁻¹))
    (L : Subgroup G) [CompactSpace L] (B : A → ℂ → G) (p : ℂ → G)
    (hd : ∀ a, MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) (B a))
    (hc : Continuous (fun q : A × Times => B q.1 (vertical q.2.val)))
    (hmove : ∀ (a : A) (z : ℂ), ∃ b, B a z = B b (vertical z.im))
    (hend : ∀ a, B a 0 ∈ L ∧ B a Complex.I ∈ L)
    (hp : p middle = 1)
    (hfill : ∀ l : L, ∃ b, ∀ z, B b z = (l : G) * p z) :
    ∀ᶠ g in 𝓝 (1 : G), ∀ᶠ z in 𝓝 middle, Commute g (p z) := by
  let hT : CompactSpace Times := timesCompact
  obtain ⟨U, J, hU, h₁, hj, hJ⟩ := euclideanChart (E := E) (G := G)
  let K : A × Times → G := fun q => B q.1 (vertical q.2.val)
  filter_upwards [smallConjugates K hc hU h₁] with g hg
  let R : G → G := fun w => conjBy w g
  have hR : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) R :=
    mulMaps hm (mulMaps hm mdifferentiable_id mdifferentiable_const) hi
  have hs (a : A) (z : ℂ) (hz : z.im ∈ Icc (0 : ℝ) 1) : R (B a z) ∈ U := by
    obtain ⟨b, he⟩ := hmove a z
    rw [he]
    exact hg (b, ⟨z.im, hz⟩)
  have hF (a : A) (z : ℂ) (hz : z.im ∈ Icc (0 : ℝ) 1) :
      MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Coordinates E) (J ∘ R) (B a z) := by
    have hJ' : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Coordinates E) J (R (B a z)) :=
      hJ (R (B a z)) (hs a z hz)
    exact hJ'.comp (B a z) (hR (B a z))
  obtain ⟨l, b, hb, he⟩ := compactChartPeak (E := E) (V := Coordinates E)
    L B p (J ∘ R) hd hc hmove hend hp hfill hF
  have hbm : B b middle = (l : G) := by rw [hb, hp, mul_one]
  filter_upwards [he, inside middle_inside] with z hz hi'
  have hr : R (B b z) = R (B b middle) :=
    hj (hs b z ⟨hi'.1.le, hi'.2.le⟩) (hs b middle middle_closed) hz
  rw [hb z, hbm] at hr
  exact commuteOfTranslate (l : G) (p z) g hr

private lemma reflectedCentral [IsTopologicalGroup G] [ConnectedSpace G]
    (hm : HolMul E G)
    (hi : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (fun x : G => x⁻¹))
    (L : Subgroup G) [CompactSpace L]
    {X Y : E} {c d : ℂ →+ Additive G}
    (hc : Generates E G X c) (hd : Generates E G Y d)
    (hcL : ∀ t : ℝ, evalLine c (t : ℂ) ∈ L)
    (hdL : ∀ t : ℝ, evalLine d (t : ℂ) ∈ L)
    (hI : gap c d Complex.I ∈ L) :
    ∀ g : G, ∀ᶠ z in 𝓝 middle, Commute g (reflected (gap c d) z) := by
  let f := gap c d
  have hf : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) f :=
    mulMaps hm (hi.comp hd.1) hc.1
  have hrev : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) (fun z : ℂ => Complex.I - z) := by
    intro z
    exact mdifferentiableAt_iff_differentiableAt.mpr
      ((differentiableAt_const Complex.I).sub differentiableAt_id)
  have hB (a : L × L × L) :
      MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) (family L f a) :=
    mulMaps hm (mulMaps hm (mulMaps hm (mulMaps hm mdifferentiable_const hf)
      mdifferentiable_const) (hi.comp (hf.comp hrev))) mdifferentiable_const
  have h₀ : f 0 ∈ L := by simp [f, gap, lineZero]
  have hend (a : L × L × L) :
      family L f a 0 ∈ L ∧ family L f a Complex.I ∈ L := by
    have both (z : ℂ) (hz : f z ∈ L) (hw : f (Complex.I - z) ∈ L) :
        family L f a z ∈ L :=
      L.mul_mem (L.mul_mem (L.mul_mem (L.mul_mem a.1.property hz)
        a.2.1.property) (L.inv_mem hw)) a.2.2.property
    exact ⟨both 0 h₀ (by rw [sub_zero]; exact hI),
      both Complex.I hI (by rw [sub_self]; exact h₀)⟩
  have hp : reflected f middle = 1 := by
    unfold reflected
    rw [middle_flip, mul_inv_cancel]
  have hfill : ∀ l : L, ∃ a : L × L × L, ∀ z,
      family L f a z = (l : G) * reflected f z := by
    intro l
    refine ⟨(l, 1, 1), ?_⟩
    intro z
    simp [family, reflected, mul_assoc]
  have hnear := conjugationPeak hm hi L (family L f) (reflected f) hB
    (familyContinuous L hf.continuous) (familyCover L c d hcL hdL) hend hp hfill
  refine allGroup (fun g => ∀ᶠ z in 𝓝 middle, Commute g (reflected f z)) hnear ?_
  intro g k hg hk
  filter_upwards [hg, hk] with z hzg hzk
  exact hzg.mul_left hzk

end Differential

/-- Uniqueness of the imaginary exponential coordinate modulo a maximal
compact subgroup. The two image sets are the left cosets xL and yL.
The elements x and y are arbitrary witnesses for the indicated
exponentials in the graph convention of CentralCompactImaginaryReturn. -/
lemma cartanCosetSeparation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ,E) ∞ G]
    (hG : IsComplexReductive E G) (L : Subgroup G) (hL : IsMaximalCompact L)
    (X Y : E) (hX : X ∈ subgroupLie E G L) (hY : Y ∈ subgroupLie E G L)
    {x y : G} (hx : ExpGraph E G (Complex.I • X) x)
    (hy : ExpGraph E G (Complex.I • Y) y)
    (heq : (fun k : G => x * k) '' (L : Set G) =
      (fun k : G => y * k) '' (L : Set G)) : X = Y := by
  have hm := hG.1
  unfold HolMul at hm
  let htG : IsTopologicalGroup G :=
    { continuous_mul := hm.continuous
      continuous_inv := hG.2.1.continuous }
  let hcpt : CompactSpace L := isCompact_iff_compactSpace.mp
    (show IsCompact (L : Set G) from hL.1)
  obtain ⟨c, hc, hcL⟩ := hX
  obtain ⟨d, hd, hdL⟩ := hY
  have hcx := graphTime hG.1 hc Complex.I hx
  have hdy := graphTime hG.1 hd Complex.I hy
  have hgap : gap c d Complex.I ∈ L := by
    unfold gap
    rw [hcx, hdy]
    have hmem : x ∈ (fun k : G => x * k) '' (L : Set G) :=
      ⟨1, L.one_mem, mul_one _⟩
    rw [heq] at hmem
    obtain ⟨k, hk, hke⟩ := hmem
    change y * k = x at hke
    rw [← hke, inv_mul_cancel_left]
    exact hk
  have hfold := reflectedCentral hG.1 hG.2.1 L hc hd hcL hdL hgap
  have hcomm := commutingLines c d hfold
  let e := differenceLine c d hcomm
  have he : Generates E G (X - Y) e := differenceGen hG.1 hc hd hcomm
  have hcentral : X - Y ∈ centralLie E G :=
    centralOfLine hG.1 he (centralDifference c d hcomm hfold)
  have hreal : X - Y ∈ subgroupLie E G L := by
    refine ⟨e, he, ?_⟩
    intro t
    change (evalLine d (t : ℂ))⁻¹ * evalLine c (t : ℂ) ∈ L
    exact L.mul_mem (L.inv_mem (hdL t)) (hcL t)
  have hreturn : ∃ u, ExpGraph E G (Complex.I • (X - Y)) u ∧ u ∈ L :=
    ⟨evalLine e Complex.I, graphAt he Complex.I, hgap⟩
  exact sub_eq_zero.mp (centralImaginaryReturn hG L hL (X - Y)
    ⟨hreal, hcentral⟩ hreturn)

end NzLean.NonlinearHarmonicMetrics.CartanCosetSeparation

end