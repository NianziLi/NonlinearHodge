import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Compact semigroups of translations

For Example 4.21 the parameter of the translation is a complex number,
but the topology in which compactness is given is that of the ambient
matrix coordinates. No continuity of the inverse parametrization is assumed.
-/

namespace NonlinearBKNMorphism.Examples.EllipticSections.AffineRadical

open Filter Set Topology Metric

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Compactness forces closure under taking negatives. The compact
principal ideals indexed by the parameters of `K` are directed under
reverse inclusion, hence they have a common point. -/
private theorem compact_translation_neg (f : ℂ → X) (hinj : Function.Injective f)
    (K : Set X) (hk : IsCompact K) (hsub : K ⊆ range f)
    (hne : K.Nonempty)
    (hadd : ∀ z w, f z ∈ K → f w ∈ K → f (z + w) ∈ K)
    (T : ℂ → X → X) (hc : ∀ z, Continuous (T z))
    (ht : ∀ z w, T z (f w) = f (z + w)) :
    ∀ z, f z ∈ K → f (-z) ∈ K := by
  let A := {z : ℂ // f z ∈ K}
  let I (z : A) := T z.1 '' K
  have hA : Nonempty A := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨w, rfl⟩ := hsub hx
    exact ⟨⟨w, hx⟩⟩
  have sub (z w : ℂ) (hw : f w ∈ K) : T (z + w) '' K ⊆ T z '' K := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, rfl⟩ := hsub hx
    exact ⟨_, hadd w v hw hx, by rw [ht, ht, add_assoc]⟩
  have hd : Directed (· ⊇ ·) I := by
    rintro ⟨z, hz⟩ ⟨w, hw⟩
    refine ⟨⟨z + w, hadd z w hz hw⟩, sub z w hw, ?_⟩
    change T (z + w) '' K ⊆ T w '' K
    rw [add_comm]
    exact sub w z hz
  have hI (z : A) : IsCompact (I z) := hk.image (hc z.1)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    I hd (fun _ => hne.image _) hI (fun z => (hI z).isClosed)
  have hxK : x ∈ K := by
    obtain ⟨z⟩ := hA
    obtain ⟨y, hy, rfl⟩ := mem_iInter.mp hx z
    obtain ⟨w, rfl⟩ := hsub hy
    rw [ht]
    exact hadd _ w z.2 hy
  obtain ⟨u, rfl⟩ := hsub hxK
  intro z hz
  obtain ⟨y, hy, he⟩ := mem_iInter.mp hx ⟨u + z, hadd u z hxK hz⟩
  obtain ⟨v, rfl⟩ := hsub hy
  change T (u + z) (f v) = f u at he
  rw [ht, hinj.eq_iff, add_assoc, add_eq_left] at he
  rwa [← neg_eq_of_add_eq_zero_right he] at hy

/-- A compact semigroup of translations in an ambient Hausdorff space
cannot contain every positive real translation. Baire's theorem supplies
a relatively open patch with bounded parameters. Translating a cluster
point of the positive ray into this patch contradicts that bound. -/
theorem compact_translations_impossible (f : ℂ → X) (hf : Continuous f)
    (hinj : Function.Injective f) (K : Set X) (hk : IsCompact K) (hsub : K ⊆ range f)
    (hr : ∀ t : ℝ, 0 < t → f t ∈ K)
    (hadd : ∀ z w, f z ∈ K → f w ∈ K → f (z + w) ∈ K)
    (htr : ∀ z : ℂ, ∃ T : X → X, Continuous T ∧ ∀ w, T (f w) = f (z + w)) :
    False := by
  choose T hc ht using htr
  have hne : K.Nonempty := ⟨_, hr 1 one_pos⟩
  have hneg := compact_translation_neg f hinj K hk hsub hne hadd T hc ht
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let : Nonempty K := hne.to_subtype
  let D (n : ℕ) := (Subtype.val : K → X) ⁻¹' (f '' closedBall 0 (n : ℝ))
  have hd (n : ℕ) : IsClosed (D n) :=
    ((isCompact_closedBall _ _).image hf).isClosed.preimage continuous_subtype_val
  have hcov : ⋃ n, D n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨v, hv⟩ := hsub x.property
    obtain ⟨n, hn⟩ := exists_nat_ge ‖v‖
    exact mem_iUnion.mpr ⟨n, v, mem_closedBall.mpr (by rwa [dist_zero_right]), hv⟩
  obtain ⟨n, y, hy⟩ := nonempty_interior_of_iUnion_of_closed hd hcov
  obtain ⟨U, hU, heq⟩ := isOpen_induced_iff.mp
    (show IsOpen (interior (D n)) from isOpen_interior)
  obtain ⟨v, hv⟩ := hsub y.property
  have hu : f v ∈ U := by
    rw [hv]
    exact (show y ∈ (Subtype.val : K → X) ⁻¹' U by rwa [heq])
  have ev : ∀ᶠ t : ℝ in atTop, f t ∈ K :=
    (eventually_gt_atTop 0).mono fun t ht => hr t ht
  obtain ⟨x, hx, hxcl⟩ := hk.exists_mapClusterPt (u := fun t : ℝ => f t)
    (f := atTop) (le_principal_iff.mpr ev)
  obtain ⟨u, rfl⟩ := hsub hx
  let z := v + -u
  have hz : f z ∈ K := hadd v (-u) (hv.symm ▸ y.property) (hneg u hx)
  have hcl := hxcl.continuousAt_comp (hc z).continuousAt
  rw [ht, show z + u = v by simp [z]] at hcl
  have hfreq : ∃ᶠ t : ℝ in atTop, f (z + t) ∈ U := by
    simpa only [Function.comp_apply, ht] using
      (hcl.frequently (p := fun a => a ∈ U) (hU.mem_nhds hu))
  obtain ⟨t, htu, htk, htgt⟩ :=
    (hfreq.and_eventually (ev.and (eventually_gt_atTop (n + ‖z‖)))).exists
  let a : K := ⟨_, hadd z _ hz htk⟩
  have ha : a ∈ (Subtype.val : K → X) ⁻¹' U := htu
  rw [heq] at ha
  obtain ⟨w, hw, he⟩ := interior_subset ha
  have he' : w = z + (t : ℂ) := hinj he
  rw [mem_closedBall, dist_zero_right, he'] at hw
  have hle := norm_sub_le (z + (t : ℂ)) z
  rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] at hle
  exact htgt.not_ge ((le_abs_self t).trans (hle.trans (add_le_add_left hw _)))

end NonlinearBKNMorphism.Examples.EllipticSections.AffineRadical

