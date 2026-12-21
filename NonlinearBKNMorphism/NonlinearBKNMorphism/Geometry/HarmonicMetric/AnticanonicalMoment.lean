import NonlinearBKNMorphism.Geometry.HarmonicMetric.MomentEquivariance
import NonlinearBKNMorphism.Geometry.HarmonicMetric.AssociatedModelDegree

/-!
# The Hamiltonian assertion of Example 3.7

For an invariant Kähler form in an anticanonical polarization class,
the compact action has a smooth equivariant moment map. No principal
bundle, extension to the total space or prescribed Hamiltonian is needed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Principal
open Filter Subfibrations Coupling.Global Bochner HarmonicMetric.DetMetric RicciGenerator
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
  [IsManifold 𝓘(ℂ,E) 1 Y] (Ω : TwoForm E Y)
  (hΩ : Subfibrations.Hermitian (baseComplex E Y) Ω)

local notation "C" => 𝓘(ℂ,E)
local notation "R" => 𝓘(ℝ,E)


namespace Moment


open NonlinearHodge.PaperGeometry
open private firstAxis secondAxis from
  NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections

variable {H : ComplexManifold.{0}} [Group H.carrier] [MulAction H.carrier Y]
  (ha : MDifferentiable ((𝓘(ℂ,H.model)).prod 𝓘(ℂ,E)) 𝓘(ℂ,E)
    (fun p : H.carrier × Y => p.1 • p.2))

local notation "T" => H.model
local notation "o" => (1 : H.carrier)
local notation "u" => (chartAt T o o)


variable {J K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  (κ : J →* H.carrier) (hk : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,H.model) ∞ (fun k => κ k))

  [LieGroup 𝓘(ℝ,K) ∞ J] [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier]
  [FiniteDimensional ℝ K] [CompactSpace J] [T2Space J]
  [T2Space Y] [CompactSpace Y]
  (hinv : ∀ (k : J) y v t, val Ω (κ k • y)
    ![D E E (fun z => κ k • z) y v,D E E (fun z => κ k • z) y t] = val Ω y ![v,t])

def EquivariantMoment : Prop :=
  ∃ μ : Y → K →L[ℝ] ℝ, ContMDiff R 𝓘(ℝ,K →L[ℝ] ℝ) ∞ μ ∧
    (∀ k : J, ∀ y ξ, μ (κ k • y) ξ = μ y (D K K (fun j => k⁻¹ * j * k) 1 ξ)) ∧
    ∀ y ξ b, D E ℝ (fun z => μ z ξ) y b = val Ω y ![D K E (fun k => κ k • y) 1 ξ,b]

include ha hk hinv in
theorem anticanonical_moment (hc : ClosedTwo Ω) {n : ℕ} (hn : 0 < n)
    (hclass : ExactTwo (Ω - ((Model.atlas Ω hΩ).tensorPower n).c₁)) :
    EquivariantMoment (K := K) Ω κ := by
  let _ := complexAtlasSmooth E Y
  let _ := realAtlasOfComplex E Y
  obtain ⟨N,hU,hg,hN⟩ := Potential.realize_class ((Model.atlas Ω hΩ).tensorPower n) hΩ hc hclass
  have hA : Anticanonical N n := by
    intro j x hx hy
    rw [hg]
    exact Model.anticanonical Ω hΩ n j x (by rwa [← hU]) hy
  have hs : ContMDiff ((𝓘(ℝ,T)).prod (𝓘(ℝ,E))) 𝓘(ℝ,E) ∞
      (fun t : H.carrier × Y => t.1 • t.2) := by
    let _ : ChartedSpace (T × E) (H.carrier × Y) := prodChartedSpace T H.carrier E Y
    have h := ha
    rw [← modelWithCornersSelf_prod] at h ⊢
    let _ : IsManifold 𝓘(ℂ,T × E) 1 (H.carrier × Y) := by
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod H.carrier Y
    exact smooth_of_complex (holomorphic_smooth h)
  let a := fun (k : J) (y : Y) => κ k • y
  have ha' : ContMDiff (𝓘(ℝ,K).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ a.uncurry :=
    hs.comp ((hk.comp contMDiff_fst).prodMk contMDiff_snd)
  have hh (k : J) : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (a k) :=
    fun y => (secondAxis (ha (κ k,y))).1
  have hmul (k l : J) : a (k*l) = a k ∘ a l := by
    funext y
    simp only [a,Function.comp_apply,map_mul,mul_smul]
  have ht (k : J) : ModelClass Ω (correction Ω N n ∘ a k) n :=
    translated_class Ω hΩ (a k) (hh k) (hinv k) N hn hA hN
  let _ : IsTopologicalGroup J := {
    continuous_mul := (contMDiff_mul 𝓘(ℝ,K) ∞ («G» := J)).continuous
    continuous_inv := (contMDiff_inv 𝓘(ℝ,K) ∞ («G» := J)).continuous }
  obtain ⟨w,hw,hi,hm⟩ := averaged_class Ω hΩ a (action_family a ha') hmul _
    (correction_smooth Ω hΩ N hn hA) ht
  exact ⟨dual (K := K) Ω κ n w,smooth_dual Ω hΩ ha κ hk n w hw hi hinv,
    equivariant Ω hΩ ha κ hk n w hw hi hinv,
    hamiltonian Ω hΩ ha κ hk n w hw hi hm hinv⟩

include ha hk hinv in
theorem polarized_moment (hc : ClosedTwo Ω) {n : ℕ} (hn : 0 < n)
    (M : Bochner.Line.Atlas E Y)
    (hM : Bochner.Line.Atlas.FrameIso ((Model.atlas Ω hΩ).tensorPower n) M)
    (hclass : ExactTwo (Ω - M.c₁)) : EquivariantMoment (K := K) Ω κ := by
  have h := hclass.sub hM.c₁_exact
  rw [sub_sub_sub_cancel_right] at h
  exact anticanonical_moment Ω hΩ ha κ hk hinv hc hn h

end Moment
end NonlinearBKNMorphism.Polarized.Principal
