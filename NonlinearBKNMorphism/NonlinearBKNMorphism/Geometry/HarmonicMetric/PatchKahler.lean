import NonlinearBKNMorphism.Geometry.HarmonicMetric.PatchPullback
import NonlinearBKNMorphism.Geometry.HarmonicMetric.PatchScalarAtlas

/-!
# Descent of Kähler metrics from a covering family

A change to one member of the cover computes the form on a general
patch. Agreement on the prescribed overlaps proves independence of
this choice and then gives a single formula on a neighborhood.
-/

noncomputable section
open Filter Set
open scoped Topology ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

namespace NonlinearBKNMorphism.Polarized.Jumping

set_option maxHeartbeats 800000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

namespace PatchPullback

variable {ι : Type*} {c : ι → Patch n Y} {A : ι → Coord n → Bilinear n}

def Covers (c : ι → Patch n Y) : Prop :=
  ∀ y, ∃ i x, x ∈ (c i).dom ∧ (c i).param x = y

def Compatible (c : ι → Patch n Y) (A : ι → Coord n → Bilinear n) : Prop :=
  ∀ i j x y, x ∈ (c i).dom → y ∈ (c j).dom → (c i).param x = (c j).param y →
    ∃ g : Coord n → Coord n, g x = y ∧ DifferentiableAt ℂ g x ∧
      (∀ᶠ z in 𝓝 x, (c i).param z = (c j).param (g z)) ∧
      ∀ v w, A i x v w = A j y (fderiv ℝ g x v) (fderiv ℝ g x w)

theorem into_cover (cover : Covers c) (d : Patch n Y) {x : Coord n} (hx : x ∈ d.dom) :
    ∃ i g, Change d (c i) x g := by
  obtain ⟨i,z,hz,he⟩ := cover (d.param x)
  obtain ⟨g,_,hg⟩ := change_at hx hz he.symm
  exact ⟨i,g,hg⟩

theorem agreement (hc : Compatible c A) (d : Patch n Y) {i j : ι} {x : Coord n}
    {g k : Coord n → Coord n} (hg : Change d (c i) x g) (hk : Change d (c j) x k) :
    pull (A i) g x = pull (A j) k x := by
  obtain ⟨f,hf,hd,he,h⟩ := hc i j _ _ hg.target hk.target
    (hg.near.self_of_nhds.symm.trans hk.near.self_of_nhds)
  have h₁ : Change (c i) (c j) (g x) f :=
    ⟨hg.target,hf.symm ▸ hk.target,hd,he⟩
  have h₂ := (hk.unique (hg.comp h₁)).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (hd.restrictScalars ℝ) (hg.diff.restrictScalars ℝ)] at h₂
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change A i (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) =
    A j (k x) (fderiv ℝ k x v) (fderiv ℝ k x w)
  rw [h,h₂]
  rfl

def glued (cover : Covers c) (A : ι → Coord n → Bilinear n) : Forms n Y := by
  classical
  exact fun d x => if hx : x ∈ d.dom then
    let h := into_cover cover d hx
    pull (A h.choose) h.choose_spec.choose x
  else 0

theorem glued_eq (cover : Covers c) (hc : Compatible c A) {d : Patch n Y} {i : ι}
    {x : Coord n} {g : Coord n → Coord n} (h : Change d (c i) x g) :
    glued cover A d x = pull (A i) g x := by
  classical
  unfold glued
  rw [dite_eq_left h.source]
  exact agreement hc d (into_cover cover d h.source).choose_spec.choose_spec h

theorem reads (cover : Covers c) (hc : Compatible c A) (i : ι) (x : Coord n)
    (hx : x ∈ (c i).dom) : glued cover A (c i) x = A i x := by
  rw [glued_eq cover hc (i := i) (Change.ident hx)]
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change A i x (fderiv ℝ id x v) (fderiv ℝ id x w) = A i x v w
  rw [fderiv_id]
  rfl

theorem descends (cover : Covers c) (hc : Compatible c A)
    {U : ι → Set (Coord n)} (ho : ∀ i, IsOpen (U i)) (hu : ∀ i, (c i).dom ⊆ U i)
    (hl : ∀ i, LocalKahler (U i) (A i)) :
    Kahler (glued cover A) := by
  have local_formula (d : Patch n Y) {x : Coord n} {i : ι} {g : Coord n → Coord n}
      (h : Change d (c i) x g) : glued cover A d =ᶠ[𝓝 x] pull (A i) g :=
    h.eventually.mono fun _ ht => glued_eq cover hc ht
  have smooth (d : Patch n Y) (x : Coord n) (hx : x ∈ d.dom) :
      ContDiffAt ℝ ∞ (glued cover A d) x := by
    obtain ⟨i,g,hg⟩ := into_cover cover d hx
    exact (pull_smooth hg.smooth ((hl i).1.contDiffAt
      ((ho i).mem_nhds (hu i hg.target)))).congr_of_eventuallyEq (local_formula d hg)
  constructor
  · intro d
    refine ⟨fun x hx => (smooth d x hx).contDiffWithinAt,?_,?_⟩
    · intro z hz
      simp [glued,hz]
    intro x hx
    obtain ⟨i,g,hg⟩ := into_cover cover d hx
    obtain ⟨hsk,hI,hp,hcl⟩ := (hl i).2.2 _ (hu i hg.target)
    rw [glued_eq cover hc hg,(local_formula d hg).fderiv_eq]
    refine ⟨fun v => hsk _,?_,?_,pull_closed hg.smooth
      ((hl i).1.contDiffAt ((ho i).mem_nhds (hu i hg.target))) hsk hcl⟩
    · intro v w
      change A i (g x) (fderiv ℝ g x (Complex.I • v)) (fderiv ℝ g x (Complex.I • w)) = _
      rw [antiTransition_linear hg.diff,antiTransition_linear hg.diff,hI]
      rfl
    · intro v hv
      change 0 < A i (g x) (fderiv ℝ g x v) (fderiv ℝ g x (Complex.I • v))
      rw [antiTransition_linear hg.diff]
      exact hp _ (fun h => hv (hg.injective (h.trans (map_zero (fderiv ℝ g x)).symm)))
  intro d e x g hx hg hdiff he v w
  have h : Change d e x g := ⟨hx,hg,hdiff,he⟩
  obtain ⟨i,k,hk⟩ := into_cover cover e hg
  rw [glued_eq cover hc (h.comp hk),glued_eq cover hc hk]
  unfold pull
  rw [fderiv_comp x (hk.diff.restrictScalars ℝ) (hdiff.restrictScalars ℝ)]
  rfl

end PatchPullback

open PatchPullback

variable {ι : Type*}

theorem exists_kahler_of_cover_on (c : ι → Patch n Y) (A : ι → Coord n → Bilinear n)
    (cover : Covers c) {U : ι → Set (Coord n)}
    (ho : ∀ i, IsOpen (U i)) (hu : ∀ i, (c i).dom ⊆ U i)
    (hl : ∀ i, LocalKahler (U i) (A i)) (hc : Compatible c A) :
    ∃ om : Forms n Y, Kahler om ∧ ∀ i x, x ∈ (c i).dom → om (c i) x = A i x :=
  ⟨glued cover A,descends cover hc ho hu hl,reads cover hc⟩

theorem exists_kahler_of_cover (c : ι → Patch n Y) (A : ι → Coord n → Bilinear n)
    (cover : ∀ y, ∃ i x, x ∈ (c i).dom ∧ (c i).param x = y)
    (hl : ∀ i, LocalKahler univ (A i))
    (hc : ∀ i j x y, x ∈ (c i).dom → y ∈ (c j).dom → (c i).param x = (c j).param y →
      ∃ g : Coord n → Coord n, g x = y ∧ DifferentiableAt ℂ g x ∧
        (∀ᶠ z in 𝓝 x, (c i).param z = (c j).param (g z)) ∧
        ∀ v w, A i x v w = A j y (fderiv ℝ g x v) (fderiv ℝ g x w)) :
    ∃ om : Forms n Y, Kahler om ∧ ∀ i x, x ∈ (c i).dom → om (c i) x = A i x :=
  exists_kahler_of_cover_on c A cover (U := fun _ => univ) (fun _ => isOpen_univ)
    (fun _ => subset_univ _) hl hc

theorem exists_cscK_of_cover (c : ι → Patch n Y) (A : ι → Coord n → Bilinear n)
    (cover : Covers c) (hl : ∀ i, LocalKahler univ (A i)) (hc : Compatible c A)
    (r : ℝ) (hs : ∀ i x, x ∈ (c i).dom → scalar (A i) x = r) :
    ∃ om : Forms n Y, Kahler om ∧ (∀ i x, x ∈ (c i).dom → om (c i) x = A i x) ∧
      ∀ d : Patch n Y, ∀ x ∈ d.dom, scalar (om d) x = r := by
  obtain ⟨om,h,hread⟩ := exists_kahler_of_cover c A cover hl hc
  refine ⟨om,h,hread,scalar_of_cover h r ?_⟩
  intro p
  obtain ⟨i,x,hx,he⟩ := cover p
  refine ⟨c i,x,hx,he,Eq.trans ?_ (hs i x hx)⟩
  apply scalar_pullback isOpen_univ (hl i) x id
    (Eventually.of_forall fun _ => differentiableAt_id) _ (mem_univ _)
  · filter_upwards [(c i).openDom.eventually_mem hx] with y hy v w
    rw [hread _ _ hy,fderiv_id]
    rfl
  · rw [fderiv_id]
    exact Function.bijective_id

end NonlinearBKNMorphism.Polarized.Jumping
