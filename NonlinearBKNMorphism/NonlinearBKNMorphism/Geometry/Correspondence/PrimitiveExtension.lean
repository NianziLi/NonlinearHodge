import NonlinearBKNMorphism.Geometry.Correspondence.PrimitiveUniqueness

/-!
Global exactness from connected lower links and local constancy on the
minimum set. Across a level, choose the additive constant by normalization
at a minimum, or by a lower point in the connected local branch otherwise.
Compact gluing makes these extensions simultaneous.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace NonlinearBKNMorphism.Primitive
variable {X : Type*} [TopologicalSpace X]

namespace Potential
variable (a : Potential X) {f : X → ℝ} {M : Set X}

/-- The constant comparing two local primitives propagates through each
connected component of the relevant sublevel. -/
theorem component {H : X → ℝ} {t : ℝ}
    (hH : ∀ y, f y < t → a.Solves M H y) {i y z : X}
    (hz : z ∈ connectedComponentIn (a.U i ∩ {w | f w < t}) y) :
    H z - a.g i z = H y - a.g i y := by
  let K := connectedComponentIn (a.U i ∩ {w | f w < t}) y
  have hk : IsPreconnected K := isPreconnected_connectedComponentIn
  let _ : PreconnectedSpace K := Subtype.preconnectedSpace hk
  have hy : y ∈ K := mem_connectedComponentIn
    (connectedComponentIn_nonempty_iff.mp ⟨z,hz⟩)
  have hc : IsLocallyConstant (fun w : K => H w - a.g i w) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro w
    obtain ⟨hw,ht⟩ := connectedComponentIn_subset _ _ w.property
    exact (continuous_subtype_val.continuousAt (x := w)).eventually (a.reads (hH w ht) hw)
  exact hc.apply_eq_of_preconnectedSpace ⟨z,hz⟩ ⟨y,hy⟩

/-- A germ across a level that restricts to the prescribed primitive below. -/
def Extends (f : X → ℝ) (M : Set X) (H : X → ℝ) (t : ℝ) (u : X → ℝ) (x : X) : Prop :=
  a.Solves M u x ∧ ∀ᶠ y in 𝓝 x, f y < t → u y = H y

theorem extends_near {H u : X → ℝ} {t : ℝ} {x : X} (hu : a.Extends f M H t u x) :
    ∀ᶠ y in 𝓝 x, a.Extends f M H t u y :=
  ((a.solves_open M u).eventually_mem hu.1).and hu.2.eventually_nhds

/-- The two alternatives for the additive constant at the boundary. -/
theorem extend_at (hM : IsClosed M) (h : Good f M)
    (hconst : ∀ x ∈ M, ∀ᶠ y in 𝓝[M] x, a.g x y = a.g x x)
    {H : X → ℝ} {t : ℝ} (hH : ∀ y, f y < t → a.Solves M H y) (x : X)
    (hx : f x ≤ t) : ∃ u, a.Extends f M H t u x := by
  rcases hx.eq_or_lt with hx | hx
  · subst t
    rcases h x with ⟨hm,hlo⟩ | ⟨hm,hcl,hlink⟩
    · refine ⟨fun y => a.g x y - a.g x x,⟨⟨x,a.mem x,?_⟩,?_⟩,?_⟩
      · exact Eventually.of_forall fun _ => by ring
      · filter_upwards [eventually_nhdsWithin_iff.mp (hconst x hm)] with y hy
        exact fun h' => sub_eq_zero.mpr (hy h')
      · exact hlo.mono fun _ hy ht => (hy.1.not_gt ht).elim
    · have hU := (a.isOpen x).mem_nhds (a.mem x)
      obtain ⟨W,hW,hc⟩ := hlink (a.U x) hU
      obtain ⟨y,hy,ht⟩ := mem_closure_iff_nhds.mp hcl W hW
      refine ⟨fun z => a.g x z + (H y - a.g x y),⟨⟨x,a.mem x,?_⟩,?_⟩,?_⟩
      · exact Eventually.of_forall fun _ => by ring
      · exact (hM.isOpen_compl.eventually_mem hm).mono fun _ hz h' => (hz h').elim
      · filter_upwards [eventually_mem_set.mpr hW] with z hz htz
        have he := a.component hH (hc y hy ht z hz htz)
        linarith
  · exact ⟨H,hH x hx,Eventually.of_forall fun _ _ => rfl⟩

/-- Extend the normalized primitive simultaneously across an entire level. -/
theorem extend_level [CompactSpace X] [T2Space X] (hf : Continuous f)
    (hM : IsClosed M) (h : Good f M)
    (hconst : ∀ x ∈ M, ∀ᶠ y in 𝓝[M] x, a.g x y = a.g x x)
    (H : X → ℝ) (t : ℝ) (hH : ∀ y, f y < t → a.Solves M H y) :
    ∃ u, ∀ x, f x ≤ t → a.Extends f M H t u x := by
  refine glue_compact (isClosed_le hf (continuous_const (y := t))).isCompact
    (a.Extends f M H t) ?_ ?_ ?_
  · intro u v x hu he
    refine ⟨a.solves_congr _ _ _ hu.1 he,?_⟩
    filter_upwards [hu.2,he] with y hy he'
    exact fun h' => he'.symm.trans (hy h')
  · intro u v x hx hu hv
    refine a.agree_below h hu.1 hv.1 ?_
    filter_upwards [hu.2,hv.2] with y hy hy' hlt
    exact (hy (lt_of_lt_of_le hlt hx)).trans (hy' (lt_of_lt_of_le hlt hx)).symm
  · intro x hx
    obtain ⟨u,hu⟩ := a.extend_at hM h hconst hH x hx
    exact ⟨u,a.extends_near hu⟩

/-- Exactness and normalization. Regularity of the global primitive
follows locally from the equality with a translate of each potential. -/
theorem exists_primitive [CompactSpace X] [T2Space X] (hf : Continuous f)
    (hM : IsClosed M) (h : Good f M)
    (hconst : ∀ x ∈ M, ∀ᶠ y in 𝓝[M] x, a.g x y = a.g x x) :
    ∃ F : X → ℝ, (∀ x ∈ M, F x = 0) ∧ ∀ i x, x ∈ a.U i →
      ∀ᶠ y in 𝓝 x, F y - a.g i y = F x - a.g i x := by
  have ext (H : X → ℝ) (t : ℝ) (hH : ∀ y, f y < t → a.Solves M H y) :
      ∃ v, ∀ y, f y ≤ t → a.Solves M v y := by
    obtain ⟨v,hv⟩ := a.extend_level hf hM h hconst H t hH
    exact ⟨v,fun y hy => (hv y hy).1⟩
  obtain ⟨F,hF⟩ := continue_compact hf (a.Solves M) (a.solves_open M)
    a.solves_congr (a.unique hf h) ext
  exact ⟨F,fun x hx => (hF x).2.self_of_nhds hx,fun _ x hx => a.reads (hF x) hx⟩

end Potential
end NonlinearBKNMorphism.Primitive
