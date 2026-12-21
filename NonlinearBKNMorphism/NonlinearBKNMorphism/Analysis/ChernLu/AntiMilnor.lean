import NonlinearBKNMorphism.Analysis.ChernLu.AntiMetric
import NonlinearBKNMorphism.Analysis.ChernLu.AntiMaximum
import NonlinearBKNMorphism.Analysis.ChernLu.NormalMilnor

/-!
# The antiholomorphic Milnor–Wood inequality

The section and the total space carry the original complex structures.
The hypothesis is imposed only on the equivariant lift. A local maximum
computation on the base curve uses the conjugated unitary coordinates,
so no global conjugate manifold or alternate section is required.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.Anti

open Complex Filter Bochner Schwarz Coupling.Global NonlinearHodge.PaperGeometry Sections
open MeasureTheory
open scoped Manifold Topology ContDiff ComplexConjugate

universe u v w

variable {Γ : Type*} [Group Γ] {P Y : ComplexManifold.{u}}
    [MulAction Γ P.carrier] [MulAction Γ Y.carrier] {X : Type v} {S : Type w} {f : X → S}
    (A : Suspension Γ P Y f)
    {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace X] [ChartedSpace (B × V) X]
    [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
    (C : A.Charts B V) (u : SmoothSection B V f)
    (hu : Lift A u)
    (Ω : Subfibrations.TwoForm B S)
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (η : Subfibrations.TwoForm Y.model Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)

variable {κ : ℝ} (hn : Module.finrank ℂ B = 1) (hb : cotangentBound Ω hΩ (-1))
    (hk : 0 < κ) (hc : sectionalBound η hη κ)

include hb in
private theorem cotangent_line [Unique (Index B)] (s : S) :
    let i : Index B := default
    (-1 : ℝ) ≤ (plane ((canonicalBase Ω hΩ).H s i i) (chartAt B s s)
      (unitaryFrame Ω hΩ s i)).re := by
  have h := hb s (fun _ => 1)
  simpa [BaseFrame.cotangent,Fintype.sum_unique] using h

include hc in
private theorem fiber_lower (p : P.carrier) :
    let m := localData A u Ω hΩ η hη (canonicalBase Ω hΩ) (canonicalFiber η hη) C hu p
    let s := A.π p
    ∀ v, κ * ‖v‖ ^ 4 ≤ fiberTerm m.G (m.u (chartAt B s s)) v v / 2 := by
  intro m s v
  let y := fiber A u p
  let g := canonicalFiber η hη
  let w := mirror Y.model v
  have he := mirror_fiberTerm Y.model (g.G y) (position η hη y y) w w (g.normal y)
  have hv : mirror Y.model w = v := mirror_mirror Y.model v
  rw [hv] at he
  change _ ≤ fiberTerm (mirrorG Y.model (g.G y)) (coord A u η hη p
    (chartAt B (A.π p) (A.π p))) v v / 2
  rw [coord_center,he]
  have h := hc y w
  have hw : ‖w‖ = ‖v‖ := mirror_norm Y.model v
  rw [hw] at h
  exact h

variable [ContinuousConstSMul Γ P.carrier] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    (hi : Isometric Γ Y η) (H : RealConnection B V f) [CompactSpace S]

include C hu hη hi H hn hb hk hc in
theorem pointwise (s : S) : energy A u Ω hΩ η s ≤ (2 * κ)⁻¹ := by
  let _ := Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp
    (show Fintype.card (Index B) = 1 by simpa [Index] using hn))
  let b := canonicalBase Ω hΩ
  let g := canonicalFiber η hη
  let e := energy A u Ω hΩ η
  have h : Continuous e := energy_continuous A C u hu Ω hΩ η hη b g hi H
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn ⟨s,Set.mem_univ s⟩ h.continuousOn
  obtain ⟨p,rfl⟩ := A.onto t
  let z := A.π p
  let i : Index B := default
  let m := localData A u Ω hΩ η hη b g C hu p
  let x := chartAt B z z
  have he : e ∘ (chartAt B z).symm =ᶠ[𝓝 x] m.size :=
    energy_metric A C u hu Ω hΩ η hη b g hi H p
  have hx : e z = m.size x := by
    have h₀ := he.self_of_nhds
    change e ((chartAt B z).symm (chartAt B z z)) = m.size x at h₀
    rwa [(chartAt B z).left_inv (mem_chart_source B z)] at h₀
  have hm : IsLocalMax m.size x := by
    filter_upwards [he] with r hr
    show m.size r ≤ m.size x
    rw [← hr,← hx]
    exact ht (Set.mem_univ _)
  refine (ht (Set.mem_univ s)).trans (hx.le.trans ?_)
  exact max_bound m (unitaryFrame Ω hΩ z i) i hk hm
    (column A C u hu Ω hΩ η hη b g p i)
    (cotangent_line Ω hΩ hb z) (fiber_lower A C u hu Ω hΩ η hη hc p)

section Integral

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S]

local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

def toledo : ℝ :=
  (2 * Real.pi)⁻¹ * wedgeDegree Ω hΩ (sectionTwo A u η)

omit [ContinuousConstSMul Γ P.carrier] [CompactSpace S] [IsManifold 𝓘(ℝ,B × V) ∞ X] in
include hn in
theorem toledo_eq :
    toledo A u Ω hΩ η =
      -((2 * Real.pi)⁻¹ * ∫ s, energy A u Ω hΩ η s ∂wedgeVolume Ω hΩ) := by
  have hn' : 0 < Module.finrank ℂ B := by rw [hn]; decide
  unfold toledo
  rw [wedgeDegree_eq_degree hΩ hn', ← wedgeVolume_eq_metric hΩ]
  unfold Bochner.degree energy
  have h : (Module.finrank ℂ B : ℝ) = 1 := by exact_mod_cast hn
  simp [h,integral_neg]

variable {genus : ℕ}
    (hvol : (wedgeVolume Ω hΩ).real Set.univ = 4 * Real.pi * (genus - 1))

include C hu hη hi H hn hb hk hc hvol in
theorem milnor_wood :
    -((genus - 1 : ℝ) / κ) ≤ toledo A u Ω hΩ η ∧ toledo A u Ω hΩ η ≤ 0 := by
  let ν := wedgeVolume Ω hΩ
  let _ : IsLocallyFiniteMeasure ν := by
    unfold ν
    rw [wedgeVolume_eq_metric hΩ]
    exact (baseMetric Ω hΩ).locallyFinite _ _
  let e := energy A u Ω hΩ η
  have he : Continuous e := energy_continuous A C u hu Ω hΩ η hη
    (canonicalBase Ω hΩ) (canonicalFiber η hη) hi H
  have h₀ : 0 ≤ ∫ s, e s ∂ν :=
    integral_nonneg (energy_nonneg A C u hu Ω hΩ η hη hi H)
  have h₁ : (∫ s, e s ∂ν) ≤ (2 * κ)⁻¹ * ν.real Set.univ := by
    have h := integral_mono (μ := ν) (he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const ((2 * κ)⁻¹)) (pointwise A C u hu Ω hΩ η hη hn hb hk hc hi H)
    simpa only [integral_const,smul_eq_mul,mul_comm] using h
  rw [toledo_eq A u Ω hΩ η hn]
  refine ⟨neg_le_neg ?_, neg_nonpos.mpr (mul_nonneg (by positivity) h₀)⟩
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (2 * Real.pi)⁻¹)).trans_eq ?_
  unfold ν
  rw [hvol]
  field_simp
  ring


variable [FiniteDimensional ℂ V] [IsManifold 𝓘(ℂ,B × V) 1 X] [T2Space S]
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (hd : Subfibrations.ClosedTwo η)

include C hη hi hn hb hk hc hvol hf hd in
/-- The two signs of the Milnor–Wood estimate with one Toledo number
for the original smooth section. -/
theorem signed_milnor_wood :
    (MDifferentiable 𝓘(ℂ,P.model) 𝓘(ℂ,Y.model) (A.lift ⟨u.map,u.right⟩).val →
      0 ≤ toledo A u Ω hΩ η ∧ toledo A u Ω hΩ η ≤ (genus - 1) / κ) ∧
    (Lift A u → -((genus - 1 : ℝ) / κ) ≤ toledo A u Ω hΩ η ∧ toledo A u Ω hΩ η ≤ 0) := by
  let H := ProductLift.connection A C hf
  constructor
  · intro hh
    have hu' := A.descend_holomorphic C (A.lift ⟨u.map,u.right⟩) hh
    have he : (A.descend (A.lift ⟨u.map,u.right⟩)).val = u.map :=
      congrArg Subtype.val (A.sectionEquiv.left_inv ⟨u.map,u.right⟩)
    rw [he] at hu'
    let s : Suspension.HolomorphicSections B V f := ⟨u,hu'⟩
    exact sectional_milnor_wood A H C (ProductLift.parallel A C hf) s Ω hΩ η hη
      hi hd hn hvol hb hk hc
  · intro ha
    exact milnor_wood A C u ha Ω hΩ η hη hn hb hk hc hi H hvol

include C hη hi hn hb hvol hf hd in
/-- The numerical specialization of Remark 3.24 for a fiber with
the indicated sectional pinching. -/
theorem rank_bound {r : ℝ} (hr : 0 < r) (hpin : sectionalBound η hη (1 / (2 * r)))
    (hs : MDifferentiable 𝓘(ℂ,P.model) 𝓘(ℂ,Y.model) (A.lift ⟨u.map,u.right⟩).val ∨ Lift A u) :
    |toledo A u Ω hΩ η| ≤ r * (2 * genus - 2) := by
  have h := signed_milnor_wood A C u Ω hΩ η hη hn hb (by positivity : 0 < 1 / (2 * r))
    hpin hi hvol hf hd
  have he : (genus - 1 : ℝ) / (1 / (2 * r)) = r * (2 * genus - 2) := by
    field_simp
  rw [← he]
  rcases hs with hs | hs
  · rw [abs_of_nonneg (h.1 hs).1]
    exact (h.1 hs).2
  · rw [abs_of_nonpos (h.2 hs).2]
    exact neg_le.mpr (h.2 hs).1

end Integral

end NonlinearBKNMorphism.ChernLu.Normal.Anti

