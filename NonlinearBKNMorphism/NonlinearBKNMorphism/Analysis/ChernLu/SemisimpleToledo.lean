import NonlinearBKNMorphism.Analysis.ChernLu.SemisimpleCocycle
import NonlinearBKNMorphism.Analysis.ChernLu.ClosedCocycle
import NonlinearBKNMorphism.Analysis.ChernLu.StandardToledo

/-!
# The Toledo functional of a semisimple homogeneous space

Closedness gives the scalar two-cocycle at the identity. Semisimplicity
gives its canonical primitive, whose restriction to the stabilizer is
an infinitesimal character. We compute the Toledo number from the
curvature of this functional in local lifts. No integral lift of the
character is needed for the real Chern–Weil integral.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Filter Bochner Coupling.Global Coupling.Associated
open scoped Manifold ContDiff Topology

variable {G E Y V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace Y] [ChartedSpace V Y]

/-- An orbit projection with local smooth lifts and invariant two-form. -/
structure HomogeneousOrbit (G E : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    (η : Subfibrations.TwoForm V Y) where
  π : G → Y
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ π
  localLift : ∀ y, ∃ σ : Y → G, ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ σ y ∧ π ∘ σ =ᶠ[𝓝 y] id
  invariant : ∀ a : G, ∃ L : Y → Y, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ L ∧
    (∀ b, π (a * b) = L (π b)) ∧
    ∀ y v w, val η (L y) ![D V V L y v,D V V L y w] = val η y ![v,w]

namespace HomogeneousOrbit

variable [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    {η : Subfibrations.TwoForm V Y} (P : HomogeneousOrbit G E η)
    (hg : Semisimple.GroupSemisimple G E) (hs : Subfibrations.SmoothTwo η)
    (hd : Subfibrations.ClosedTwo η)

def form : LinearMap.BilinForm ℝ E :=
  let L := (D E V P.π 1).toLinearMap
  LinearMap.BilinForm.comp (Graphs.Hamiltonian.bilinear (val η (P.π 1))) L L

include hg hs hd in
theorem unique_functional :
    ∃! χ : E →L[ℝ] ℝ, ∀ a b, χ (commutator G a b) =
      val η (P.π 1) ![D E V P.π 1 a,D E V P.π 1 b] :=
  Semisimple.group_cocycle G E hg P.form
    (fun a b => Coupling.swap_two (val η (P.π 1)) (D E V P.π 1 a) (D E V P.π 1 b))
    (closed_cocycle η hs hd P.π P.smooth P.invariant)

def functional (hg : Semisimple.GroupSemisimple G E) (hs : Subfibrations.SmoothTwo η)
    (hd : Subfibrations.ClosedTwo η) : E →L[ℝ] ℝ :=
  (P.unique_functional hg hs hd).choose

theorem on_bracket (a b : E) :
    P.functional hg hs hd (commutator G a b) =
      val η (P.π 1) ![D E V P.π 1 a,D E V P.π 1 b] :=
  (P.unique_functional hg hs hd).choose_spec.1 a b

/-- The restriction vanishes on brackets in the isotropy algebra. -/
theorem character_of_isotropy (a b : E) (ha : D E V P.π 1 a = 0) :
    P.functional hg hs hd (commutator G a b) = 0 := by
  rw [P.on_bracket,ha]
  exact DFunLike.congr_fun (map_zero (Graphs.Hamiltonian.bilinear (val η (P.π 1)))) _


/-- The primitive is invariant under the entire stabilizer, including
the disconnected components. -/
theorem stabilizer_invariant (g : G) (hg' : P.π g = P.π 1) (v : E) :
    P.functional hg hs hd (adjoint E g v) = P.functional hg hs hd v := by
  have hi : P.π g⁻¹ = P.π 1 := by
    obtain ⟨L,_,he,_⟩ := P.invariant g⁻¹
    calc P.π g⁻¹ = L (P.π 1) := by simpa using he 1
         _ = L (P.π g) := by rw [hg']
         _ = P.π 1 := by rw [← he,inv_mul_cancel]
  obtain ⟨L,hL,he,hη⟩ := P.invariant g
  let f := fun h : G => g * h * g⁻¹
  have hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hp : P.π ∘ f = L ∘ P.π := by
    funext h
    obtain ⟨T,_,ht,_⟩ := P.invariant h
    change P.π (g*h*g⁻¹) = L (P.π h)
    rw [mul_assoc,he,ht,hi,← ht,mul_one]
  have he₁ : L (P.π 1) = P.π 1 := by rw [← he,mul_one,hg']
  have h₀ : f 1 = 1 := by simp [f]
  have hm := mfderiv_comp (1:G) (f := f) (g := P.π)
    (P.smooth.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _)
  rw [hp,mfderiv_comp 1 (hL.mdifferentiable (by simp) _)
    (P.smooth.mdifferentiable (by simp) _),h₀] at hm
  have hd' (x : E) : D E V P.π 1 (adjoint E g x) =
      D V V L (P.π 1) (D E V P.π 1 x) := DFunLike.congr_fun hm.symm x
  let ψ := (P.functional hg hs hd).comp (adjoint E g)
  have hψ (a b : E) : ψ (commutator G a b) =
      val η (P.π 1) ![D E V P.π 1 a,D E V P.π 1 b] := by
    unfold ψ
    rw [ContinuousLinearMap.comp_apply,adjoint_commutator,P.on_bracket,
      hd',hd']
    have h := hη (P.π 1) (D E V P.π 1 a) (D E V P.π 1 b)
    rw [he₁] at h
    exact h
  exact DFunLike.congr_fun ((P.unique_functional hg hs hd).choose_spec.2 ψ hψ) v

def character (hg : Semisimple.GroupSemisimple G E) (hs : Subfibrations.SmoothTwo η)
    (hd : Subfibrations.ClosedTwo η) : ToledoCharacter G E η where
  π := P.π
  smooth := P.smooth
  invariant := P.invariant
  localLift := P.localLift
  χ := P.functional hg hs hd
  q := 1
  positive := one_pos
  normalized a b := by rw [P.on_bracket,one_mul]

end HomogeneousOrbit

open Schwarz NonlinearHodge.PaperGeometry
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped InnerProductSpace

namespace General.Representation

universe u
attribute [local instance] quotientUnderlying

variable {K : PointedBase.{u}} (L : Representation K)
    [CompactSpace K.S.carrier]
    [MeasurableSpace K.S.model] [BorelSpace K.S.model]
    [MeasurableSpace K.S.carrier] [BorelSpace K.S.carrier]

local instance : FiniteDimensional ℝ K.S.model := Module.Finite.trans (R := ℝ) ℂ K.S.model

variable (Ω : Subfibrations.TwoForm K.S.model K.S.carrier)
    (hΩ : Subfibrations.Hermitian (baseComplex K.S.model K.S.carrier) Ω)
    (η : Subfibrations.TwoForm L.Y.model L.Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex L.Y.model L.Y.carrier) η)
    (hp : Preserves L η) (hd : Subfibrations.ClosedTwo η)
    (hn : Module.finrank ℂ K.S.model = 1)
    (hK : ∀ s, gaussian Ω hΩ s = -1)
    {g : ℕ} (hg : HasGenus K.S.carrier g) (h2 : 2 ≤ g)

variable [ContractibleSpace L.Y.carrier]
    (φ : Suspension.Equivariant K.PiOne (Canonical.cover K) L.Y)
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    {T : KahlerTensor U} {C : SymmetricCurvature T}


variable {H A : Type*} [Group H] [TopologicalSpace H]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [ChartedSpace A H]
    [LieGroup 𝓘(ℝ,A) ∞ H] [FiniteDimensional ℝ A]
    (P : HomogeneousOrbit H A η) (hH : Semisimple.GroupSemisimple H A)

local instance : FiniteDimensional ℝ L.Y.model := Module.Finite.trans (R := ℝ) ℂ L.Y.model

include hp hn in
theorem semisimple_character (u : SmoothSections L) :
    characterDegree L Ω hΩ η (P.character hH hη.1 hd) u =
      toledoInvariant L Ω hΩ η := by
  have h := character_toledo L Ω hΩ η hη hp hd (P.character hH hη.1 hd) u hn
  rw [show (P.character hH hη.1 hd).q = 1 from rfl,div_one] at h
  exact h

include hp hK hg h2 hn in
theorem semisimple_toledo (hs : C.Standard) (hm : HomogeneousModel η hη hd T)
    (hφ : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) φ.val ∨
      ∀ p, Anti.At K.S.model L.Y.model φ.val p)
    (u : SmoothSections L) :
    |characterDegree L Ω hΩ η (P.character hH hη.1 hd) u| ≤ C.rank * (2 * (g : ℝ) - 2) := by
  rw [semisimple_character L Ω hΩ η hη hp hd hn P hH u]
  exact standard_toledo L Ω hΩ η hη hp hd hn hK hg h2 φ hs hm hφ

end General.Representation
end NonlinearBKNMorphism.ChernLu.Normal
