import NonlinearBKNMorphism.Geometry.Correspondence.PrimitiveGluing

/-!
Local primitives of a closed real one-form are specified up to locally
constant differences. The bottom set normalizes the additive constants.
At a non-minimum the lower sublevel determines the germ uniquely.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace NonlinearBKNMorphism.Primitive
variable {X : Type*} [TopologicalSpace X]

/-- Local representatives of a class of closed real one-forms. -/
structure Potential (X : Type*) [TopologicalSpace X] where
  U : X → Set X
  isOpen : ∀ i, IsOpen (U i)
  mem : ∀ i, i ∈ U i
  g : X → X → ℝ
  change : ∀ i j x, x ∈ U i → x ∈ U j →
    ∀ᶠ y in 𝓝 x, g i y - g j y = g i x - g j x

/-- The sublevel cannot split into locally separated branches just below
a non-minimum. The definition also records the local minimum alternative. -/
def Good (f : X → ℝ) (M : Set X) : Prop :=
  ∀ x, (x ∈ M ∧ ∀ᶠ y in 𝓝 x, f x ≤ f y ∧ (f y = f x → y ∈ M)) ∨
    (x ∉ M ∧ x ∈ closure {y | f y < f x} ∧
      ∀ O ∈ 𝓝 x, ∃ W ∈ 𝓝 x, ∀ y ∈ W, f y < f x →
        ∀ z ∈ W, f z < f x → z ∈ connectedComponentIn (O ∩ {w | f w < f x}) y)

namespace Potential

variable (a : Potential X) {f : X → ℝ} {M : Set X} {u v : X → ℝ} {x : X}

/-- A germ of a primitive normalized on the local minimum set. -/
def Solves (M : Set X) (u : X → ℝ) (x : X) : Prop :=
  (∃ i, x ∈ a.U i ∧ ∀ᶠ y in 𝓝 x, u y - a.g i y = u x - a.g i x) ∧
    ∀ᶠ y in 𝓝 x, y ∈ M → u y = 0

theorem solves_open (M : Set X) (u : X → ℝ) : IsOpen {x | a.Solves M u x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨⟨i,hi,he⟩,hn⟩
  filter_upwards [(a.isOpen i).eventually_mem hi,he.eventually_nhds,hn.eventually_nhds]
    with y hy hey hny
  exact ⟨⟨i,hy,hey.mono fun _ hz => hz.trans hey.self_of_nhds.symm⟩,hny⟩

theorem solves_congr (u v : X → ℝ) (x : X) (hu : a.Solves M u x)
    (he : u =ᶠ[𝓝 x] v) : a.Solves M v x := by
  obtain ⟨⟨i,hi,hu⟩,hn⟩ := hu
  refine ⟨⟨i,hi,?_⟩,?_⟩
  · filter_upwards [hu,he] with y h hy
    rwa [← hy,← he.eq_of_nhds]
  · filter_upwards [hn,he] with y h hy
    rwa [← hy]

theorem reads (hu : a.Solves M u x) {i : X} (hi : x ∈ a.U i) :
    ∀ᶠ y in 𝓝 x, u y - a.g i y = u x - a.g i x := by
  obtain ⟨j,hj,he⟩ := hu.1
  filter_upwards [he,a.change j i x hj hi] with y h₁ h₂
  linarith

theorem difference (hu : a.Solves M u x) (hv : a.Solves M v x) :
    ∀ᶠ y in 𝓝 x, u y - v y = u x - v x := by
  filter_upwards [a.reads hu (a.mem x),a.reads hv (a.mem x)] with y h₁ h₂
  linarith

theorem agree (hu : a.Solves M u x) (hv : a.Solves M v x) (he : u x = v x) :
    u =ᶠ[𝓝 x] v :=
  (a.difference hu hv).mono fun _ h => sub_eq_zero.mp (h.trans (sub_eq_zero.mpr he))

/-- Agreement directly below a point fixes the germ at that point. -/
theorem agree_below (h : Good f M) (hu : a.Solves M u x) (hv : a.Solves M v x)
    (he : ∀ᶠ y in 𝓝 x, f y < f x → u y = v y) :
    u =ᶠ[𝓝 x] v := by
  apply a.agree hu hv
  rcases h x with ⟨hx,_⟩ | ⟨_,hx,_⟩
  · exact (hu.2.self_of_nhds hx).trans (hv.2.self_of_nhds hx).symm
  · obtain ⟨y,⟨h₁,h₂⟩,hy⟩ := mem_closure_iff_nhds.mp hx _ ((a.difference hu hv).and he)
    exact sub_eq_zero.mp (h₁.symm.trans (sub_eq_zero.mpr (h₂ hy)))

/-- A first point of disagreement would have equal germs from below.
This does not require continuity of the local representatives. -/
theorem unique [CompactSpace X] (hf : Continuous f) (h : Good f M) (u v : X → ℝ)
    (x : X) (hu : ∀ y, f y ≤ f x → a.Solves M u y) (hv : ∀ y, f y ≤ f x → a.Solves M v y) :
    u x = v x := by
  let G := {y | u =ᶠ[𝓝 y] v}
  have ho : IsOpen G := isOpen_iff_mem_nhds.mpr fun _ hy =>
    (show u =ᶠ[𝓝 _] v from hy).eventually_nhds
  let K := {y | f y ≤ f x} ∩ Gᶜ
  have hc : IsCompact K := ((isClosed_le hf continuous_const).inter ho.isClosed_compl).isCompact
  by_contra he
  have hx : x ∈ K := ⟨le_refl (f x),fun hx => he (EventuallyEq.eq_of_nhds hx)⟩
  obtain ⟨z,⟨hz,hn⟩,hm⟩ := hc.exists_isMinOn ⟨x,hx⟩ hf.continuousOn
  apply hn
  refine a.agree_below h (hu z hz) (hv z hz) (Eventually.of_forall fun y hy => ?_)
  apply EventuallyEq.eq_of_nhds
  by_contra h'
  exact (not_lt.mpr (hm (show y ∈ K from ⟨hy.le.trans hz,h'⟩))) hy

end Potential
end NonlinearBKNMorphism.Primitive
