import ComplexFiberBundle.Topology.Surfaces.FrameReparametrization
import ComplexFiberBundle.Topology.Surfaces.PairWordReduction

noncomputable section
open Set Metric Filter
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {α : Type*} {a b : α → I → RoundDisk}
  {w u v : List α} {x y : RoundDisk} {i j : α}
variable {S : Type*} [TopologicalSpace S] {rev : α → α} {q : RoundDisk → S}

def Respects {Y : Type*} (rev : α → α) (w : List α) (a : α → I → RoundDisk)
    (q : RoundDisk → Y) : Prop :=
  ∀ i ∈ w, ∀ t, q (a i t) = q (a (rev i) (σ t))

def WordStep (rev : α → α) (w : List α) (a : α → I → RoundDisk)
    (x y : RoundDisk) : Prop :=
  ∃ i ∈ w, ∃ t, a i t = x ∧ a (rev i) (σ t) = y

/-- The value of every function respecting the edge identifications is
constant on the fibers. Predicates suffice as tests. -/
structure WordMap (rev : α → α) (w : List α) (a : α → I → RoundDisk)
    (q : RoundDisk → S) : Prop where
  cont : Continuous q
  onto : Function.Surjective q
  respects : Respects rev w a q
  tests : ∀ k : RoundDisk → Prop, Respects rev w a k → ∀ x y, q x = q y → k x = k y

def Models (S : Type*) [TopologicalSpace S] (rev : α → α) (w : List α) : Prop :=
  ∃ (a : α → I → RoundDisk) (q : RoundDisk → S), Frame w a ∧ WordMap rev w a q

lemma Respects.sound {Y : Type*} {k : RoundDisk → Y} (h : Respects rev w a k)
    {x y : RoundDisk} (he : Relation.EqvGen (WordStep rev w a) x y) : k x = k y := by
  induction he with
  | rel x y e =>
    obtain ⟨i,hi,t,rfl,rfl⟩ := e
    exact h i hi t
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

theorem WordMap.fibers (h : WordMap rev w a q) (x y : RoundDisk) :
    q x = q y ↔ Relation.EqvGen (WordStep rev w a) x y := by
  refine ⟨fun he => ?_,fun he => h.respects.sound he⟩
  let K := Relation.EqvGen (WordStep rev w a) x
  have hk : Respects rev w a K := by
    intro i hi t
    have he : WordStep rev w a (a i t) (a (rev i) (σ t)) := ⟨i,hi,t,rfl,rfl⟩
    apply propext
    exact ⟨fun e => .trans _ _ _ e (.rel _ _ he),fun e => .trans _ _ _ e (.symm _ _ (.rel _ _ he))⟩
  have hx : K x := .refl _
  exact (h.tests K hk x y he).mp hx

theorem WordMap.cycle (h : WordMap rev (u ++ v) a q) : WordMap rev (v ++ u) a q :=
  ⟨h.cont,h.onto,fun i hi => h.respects i (by simpa [or_comm] using hi),
    fun k hk => h.tests k (fun i hi => hk i (by simpa [or_comm] using hi))⟩

theorem Models.cycle (h : Models S rev (u ++ v)) : Models S rev (v ++ u) := by
  obtain ⟨a,q,ha,hq⟩ := h
  exact ⟨a,q,ha.cycle,hq.cycle⟩

/-- Any disk parametrization with the same list of labels can replace
the given one without changing the quotient space. -/
theorem Models.reparametrize (h : Models S rev w) (hw : PairedWord rev w)
    (ha : Frame w a) : ∃ q : RoundDisk → S, WordMap rev w a q := by
  obtain ⟨b,q,hb,hq⟩ := h
  obtain ⟨e,he⟩ := ha.disk_equiv hb
  refine ⟨q ∘ e,hq.cont.comp e.continuous,hq.onto.comp e.surjective,?_,?_⟩
  · intro i hi t
    simp only [Function.comp_apply,he i hi,he _ (hw.2 i hi)]
    exact hq.respects i hi t
  intro k hk x y hxy
  have hy : Respects rev w b (k ∘ e.symm) := by
    intro i hi t
    simp only [Function.comp_apply,← he i hi,← he _ (hw.2 i hi),e.symm_apply_apply]
    exact hk i hi t
  simpa only [Function.comp_apply,e.symm_apply_apply] using hq.tests _ hy (e x) (e y) hxy

abbrev WordSpace (rev : α → α) (w : List α) (a : α → I → RoundDisk) :=
  Quotient (Relation.EqvGen.setoid (WordStep rev w a))

theorem WordMap.homeomorph [T2Space S] (h : WordMap rev w a q) :
    ∃ e : WordSpace rev w a ≃ₜ S, ∀ z, e (Quotient.mk _ z) = q z := by
  let g : WordSpace rev w a → S := Quotient.lift q fun _ _ e => h.respects.sound e
  have hc : Continuous g := isQuotientMap_quotient_mk'.continuous_iff.mpr h.cont
  have hi : Function.Injective g := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun z t e => Quotient.sound ((h.fibers z t).mp e)
  have hs : Function.Surjective g := by
    intro x
    obtain ⟨z,hz⟩ := h.onto x
    exact ⟨Quotient.mk _ z,hz⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hi,hs⟩) hc,fun _ => rfl⟩

theorem Models.homeomorph [T2Space S] (h : Models S rev w) (hw : PairedWord rev w)
    (ha : Frame w a) : Nonempty (WordSpace rev w a ≃ₜ S) := by
  obtain ⟨q,hq⟩ := h.reparametrize hw ha
  exact ⟨hq.homeomorph.choose⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
