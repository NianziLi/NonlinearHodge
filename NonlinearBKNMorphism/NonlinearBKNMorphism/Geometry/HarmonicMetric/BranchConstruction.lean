import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardBranch

/-!
# Branch data from a map to the dual square torus

Use the specified parameter at the ramification point. Off that point
subtract the fixed lift of its image from arbitrary local lifts of the
map. Shrinking the other neighborhoods to omit the ramification point
retains the covering and makes the distinguished patch unique there.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
open Examples Poincare
local notation "J" => 𝓘(ℂ,ℂ)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S]
  (b : S → Square.Torus)
  (b_local_on : ∀ s, ∃ f : S → ℂ, ∀ᶠ x in 𝓝 s, ContMDiffAt J J ∞ f x ∧ b x = Square.π (f x))

include b_local_on in
theorem exists_of_chart (e : OpenPartialHomeomorph S ℂ) (b₀ : ℂ)
    (htarget : 0 ∈ e.target) (he : ContMDiffOn J J ∞ e e.source)
    (he' : ContMDiffOn J J ∞ e.symm e.target)
    (hformula : ∀ᶠ t in 𝓝 (0 : ℂ), b (e.symm t) = Square.π (b₀ + branch t)) :
    ∃ B : Branch S, B.o = e.symm 0 ∧ B.t = ⇑e ∧ B.arc = ⇑e.symm ∧
      ∀ i s, s ∈ B.U i → b s = Square.π (b₀ + B.w i s) := by
  let o := e.symm 0
  have ho : o ∈ e.source := e.map_target htarget
  have hz : e o = 0 := e.right_inv htarget
  have ha : ContMDiffAt J J ∞ e.symm 0 := he'.contMDiffAt (e.open_target.mem_nhds htarget)
  have hreg : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ Lattice.domain ∧ ContDiffAt ℂ ∞ branch t := by
    have h₀ : (0 : ℂ) ∈ Lattice.domain := by simpa using Lattice.real_mem 0
    filter_upwards [Lattice.open_domain.eventually_mem h₀, g_branch_near] with t ht hu
    exact ⟨ht, hu.1⟩
  have ht : Tendsto e (𝓝 o) (𝓝 0) := hz ▸ (e.continuousAt ho).tendsto
  have patch (i : S) : ∃ (w : S → ℂ) (U : Set S), IsOpen U ∧ i ∈ U ∧
      ∀ s ∈ U, ContMDiffAt J J ∞ w s ∧ b s = Square.π (b₀ + w s) ∧
        (s = o → i = o) ∧ (i = o → s ∈ e.source ∧ e s ∈ Lattice.domain ∧ w s = branch (e s)) := by
    by_cases hi : i = o
    · subst i
      obtain ⟨U, hU, hOp, hmem⟩ := mem_nhds_iff.mp
        ((e.open_source.eventually_mem ho).and ((ht.eventually hreg).and (ht.eventually hformula)))
      refine ⟨branch ∘ e, U, hOp, hmem, ?_⟩
      intro s hs
      obtain ⟨hs', ⟨hd, hb⟩, hw⟩ := hU hs
      rw [e.left_inv hs'] at hw
      exact ⟨(contMDiffAt_iff_contDiffAt.mpr hb).comp s
        (he.contMDiffAt (e.open_source.mem_nhds hs')), hw, fun _ => rfl, fun _ => ⟨hs',hd,rfl⟩⟩
    · obtain ⟨f, hf⟩ := b_local_on i
      obtain ⟨U, hU, hOp, hmem⟩ := mem_nhds_iff.mp (hf.and (isOpen_ne_fun continuous_id
        (continuous_const (y := o)) |>.eventually_mem (show id i ≠ o from hi)))
      refine ⟨fun s => f s - b₀, U, hOp, hmem, ?_⟩
      intro s hs
      obtain ⟨⟨hd,hw⟩, hn⟩ := hU hs
      have hsub : ContDiffAt ℂ ∞ (fun z : ℂ => z - b₀) (f s) := by fun_prop
      exact ⟨(contMDiffAt_iff_contDiffAt.mpr hsub).comp s hd, by simpa using hw,
        fun h => (hn h).elim, fun h => (hi h).elim⟩
  choose w U hop hmem h using patch
  have hs (s : S) (hu : s ∈ U o) := (h o s hu).2.2.2 rfl
  refine ⟨{
    o := o
    U := U
    isOpen := hop
    mem := hmem
    unique := fun i hi => (h i o hi).2.2.1 rfl
    w := w
    hol := fun i s hu => (h i s hu).1
    agrees := ?_
    t := e
    t_zero := hz
    t_ne := ?_
    t_hol := fun s hu => he.contMDiffAt (e.open_source.mem_nhds (hs s hu).1)
    good := fun s hu => (hs s hu).2.1
    center := fun s hu => (hs s hu).2.2
    arc := e.symm
    arc_zero := rfl
    arc_inv := ?_
    arc_hol := ha
  }, rfl, rfl, rfl, fun i s hu => (h i s hu).2.1⟩
  · intro i j s hi hj
    have hd := ((h j s hj).2.1).symm.trans (h i s hi).2.1
    rw [map_add, map_add, add_right_inj] at hd
    have hz' : Square.π (w j s - w i s) = 0 := by rw [map_sub, hd, sub_self]
    exact (QuotientAddGroup.eq_zero_iff _).mp hz'
  · intro s hu hn heq
    exact hn (e.injOn (hs s hu).1 ho (heq.trans hz.symm))
  · filter_upwards [ha.continuousAt.eventually ((hop o).eventually_mem (hmem o)),
      e.open_target.eventually_mem htarget] with r hr ht'
    exact ⟨hr, e.right_inv ht'⟩

include b_local_on in
theorem of_local (branch_chart : ∃ (e : OpenPartialHomeomorph S ℂ) (b₀ : ℂ),
    0 ∈ e.target ∧ ContMDiffOn J J ∞ e e.source ∧ ContMDiffOn J J ∞ e.symm e.target ∧
    ∀ᶠ t in 𝓝 (0 : ℂ), b (e.symm t) = Square.π (b₀ + branch t)) :
    Nonempty (Branch S) := by
  obtain ⟨e,b₀,ht,he,he',hf⟩ := branch_chart
  obtain ⟨B,_⟩ := exists_of_chart b b_local_on e b₀ ht he he' hf
  exact ⟨B⟩

end NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
