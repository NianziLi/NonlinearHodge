import ComplexFiberBundle.Geometry.HodgeVariation.ModelEquivariantFrames
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedSliceLabel

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G E R Z ι ν κ η : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {S T P Q : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace P] [TopologicalSpace Q]
    {H : Charts G Z η} {e : η}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {D : Parameter} {A : Atlas P E S G ι}
    {B : D.Pts → Atlas Q R T G ν} {c : D.Pts → κ → OpenPartialHomeomorph T ℂ}
    {a : D.Pts → S ≃ₜ T} {u : D.Pts → FixedTensor ι E Z}
    {x : ∀ t, stableClasses (B t) (c t) H e F}

/-- Classifying in the marked coordinates is equivalent to admitting
an analytic family in the original coordinates, with exactly the given
labels. In particular the inverse uses only pointwise bundle maps. -/
theorem represents_iff_labels (hl : ∀ t, Labels (a t) A (u t) (x t)) :
    represents (D := D) F B c H e x ↔
      ∃ f : Frames D (fun _ => P) κ Z,
        familyIn (fun _ => A) (fun t => markedCurveCharts (a t) (c t)) H u f := by
  have rel (v : ∀ t, Subtype (stablePair (B t) (c t) H e F))
      (hv : ∀ t, Quot.mk _ (v t) = x t) :
      ∀ t, Isom.gauge A (markedPullbackAtlas (a t) (B t)) (u t) (v t).val := by
    intro t
    have h := hl t
    rw [← hv t] at h
    exact (labels_mk _).mp h
  constructor
  · rintro ⟨v,hv,f,hf⟩
    apply (familyIn_model_iff (rel v hv)).mpr
    exact ⟨f,(familyIn_pull a B c H _ f).mpr hf⟩
  · intro hf
    choose v hv using fun t => Quot.exists_rep (x t)
    obtain ⟨f,hf'⟩ := (familyIn_model_iff (rel v hv)).mp hf
    exact ⟨v,hv,f,(familyIn_pull a B c H _ f).mp hf'⟩

section Whole
variable {Y : Type*} [TopologicalSpace Y] {N : ComplexBase Y}
    {B₀ : Y → Atlas Q R T G ν} {c₀ : Y → κ → OpenPartialHomeomorph T ℂ}
    {w : D.Pts → Space F B₀ c₀ H e}

/-- This applies to every parameter including an arbitrary open subset
of a slice. The labels already contain the marking and stable orbit. -/
theorem families_iff_labels (hl : ∀ t, Labels (a t) A (u t) (w t).2.val) :
    families F B₀ c₀ H e N D w ↔ N.plots D (fun t => (w t).1) ∧
      ∃ f : Frames D (fun _ => P) κ Z,
        familyIn (fun _ => A) (fun t => markedCurveCharts (a t) (c₀ (w t).1)) H u f :=
  and_congr_right' (represents_iff_labels hl)

theorem families_of_labels
    (hp : N.plots D (fun t => (w t).1))
    {f : Frames D (fun _ => P) κ Z}
    (hf : familyIn (fun _ => A) (fun t => markedCurveCharts (a t) (c₀ (w t).1)) H u f)
    (hl : ∀ t, Labels (a t) A (u t) (w t).2.val) :
    families F B₀ c₀ H e N D w :=
  (families_iff_labels hl).mpr ⟨hp,f,hf⟩

/-- The analytic frames can be defined on a larger test space. Only
the restricted parameters need to carry stable labels. -/
theorem families_on_labels {D' : Parameter} (k : D'.Pts → D.Pts) (hk : ParamHol D' D k)
    (w' : D'.Pts → Space F B₀ c₀ H e) (hp : N.plots D' (fun t => (w' t).1))
    {d : D.Pts → κ → OpenPartialHomeomorph S ℂ} {f : Frames D (fun _ => P) κ Z}
    (hf : familyIn (fun _ => A) d H u f)
    (he : ∀ t, d (k t) = markedCurveCharts (a (k t)) (c₀ (w' t).1))
    (hl : ∀ t, Labels (a (k t)) A (u (k t)) (w' t).2.val) :
    families F B₀ c₀ H e N D' w' := by
  have hf' := familyIn_precomp _ _ _ _ _ hf k hk
  rw [funext he] at hf'
  exact families_of_labels hp hf' hl

end Whole

section Slice
variable {Y : Type*} [TopologicalSpace Y] {N : ComplexBase Y}
    {B₀ : Y → Atlas Q R S G ν} {c₀ : Y → κ → OpenPartialHomeomorph S ℂ}
    {w : D.Pts → Space F B₀ c₀ H e} [T2Space S] [CompactSpace S]
    [ChartedSpace SurfaceMarking.Plane S] {o : SurfaceOrientation S} {g : ℕ}
    {α : D.Pts → DirectDiffeo o} {d : D.Pts → κ → OpenPartialHomeomorph S ℂ}

/-- On the given analytic parameter, equivalence under marked
biholomorphism and bundle gauge identifies the slice family criterion
with the stable quotient criterion in both directions. -/
theorem families_iff_ctwLabels (hc : RelativeCoordinates N c₀) (hg : HasGenus S g)
    (h2 : 2 ≤ g) (ha : ∀ t, isotopyClass o (α t) = isotopyClass o (MarkedMaps.unitMark o))
    (he : ∀ t, d t = markedCurveCharts (MarkedAtlas.surfaceHomeo (α t)) (c₀ (w t).1))
    (hl : ∀ t, CTWLabel o (d t) A (u t) (w t).2.val) :
    families F B₀ c₀ H e N D w ↔ N.plots D (fun t => (w t).1) ∧
      ∃ f : Frames D (fun _ => P) κ Z, familyIn (fun _ => A) d H u f := by
  have h (t : D.Pts) : Labels (MarkedAtlas.surfaceHomeo (α t)) A (u t) (w t).2.val := by
    apply (ctwLabel_iff (InCurveCharts.of_relative hc (w t).1) hg h2 (ha t)).mp
    rw [← he t]
    exact hl t
  rw [funext he]
  exact families_iff_labels h

theorem families_of_ctwLabels (hc : RelativeCoordinates N c₀) (hg : HasGenus S g)
    (h2 : 2 ≤ g) (ha : ∀ t, isotopyClass o (α t) = isotopyClass o (MarkedMaps.unitMark o))
    (he : ∀ t, d t = markedCurveCharts (MarkedAtlas.surfaceHomeo (α t)) (c₀ (w t).1))
    (hp : N.plots D (fun t => (w t).1))
    {f : Frames D (fun _ => P) κ Z} (hf : familyIn (fun _ => A) d H u f)
    (hl : ∀ t, CTWLabel o (d t) A (u t) (w t).2.val) :
    families F B₀ c₀ H e N D w :=
  (families_iff_ctwLabels hc hg h2 ha he hl).mpr ⟨hp,f,hf⟩

end Slice

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
