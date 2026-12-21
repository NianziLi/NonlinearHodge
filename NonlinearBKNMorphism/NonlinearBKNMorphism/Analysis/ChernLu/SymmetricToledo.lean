import NonlinearBKNMorphism.Analysis.ChernLu.CartanPinching
import NonlinearBKNMorphism.Analysis.ChernLu.ToledoCharacterDegree
import NonlinearBKNMorphism.Analysis.ChernLu.CellularToledo

/-!
# Toledo and rank via a symmetric tangent model

A single normalized Cartan frame in the tangent model at the origin
suffices. The other tangent spaces use the model through the
homogeneous identifications of their diagonal curvature functions.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Bochner Schwarz NonlinearHodge.PaperGeometry HalfPlane
open scoped InnerProductSpace Manifold Topology ContDiff

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

/-- The real dimension of the specified maximal flat. -/
theorem SymmetricCurvature.CartanFrame.rank {T : KahlerTensor U}
    {C : SymmetricCurvature T} {r : ℕ} (A : C.CartanFrame r) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range A.axis)) = r := by
  have ho : Orthonormal ℂ A.axis := ⟨A.unit,A.orthogonal⟩
  simpa using finrank_span_eq_card (ho.linearIndependent.restrict_scalars' (R := ℝ))

variable [FiniteDimensional ℂ U]

/-- The curvature tensor at each point, expressed through the
homogeneous tangent identification with the origin. -/
def HomogeneousModel {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S]
    (η : Subfibrations.TwoForm B S) (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hd : Subfibrations.ClosedTwo η) (T : KahlerTensor U) : Prop :=
  ∀ y, ∃ J : Model B ≃ₗᵢ[ℂ] U, ∀ v, (Kahler.rawTensor η hη hd y).K v v = T.K (J v) (J v)

theorem sectional_of_cartan {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S]
    (η : Subfibrations.TwoForm B S) (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hd : Subfibrations.ClosedTwo η)
    {T : KahlerTensor U} {C : SymmetricCurvature T} {r : ℕ} (hr : 0 < r)
    (A : C.CartanFrame r) (hm : HomogeneousModel η hη hd T) :
    sectionalBound η hη (1 / (2 * r)) := by
  intro y v
  obtain ⟨J,hJ⟩ := hm y
  have h := A.pinching hr (J v)
  rw [J.norm_map] at h
  rw [curvature_identity η hη hd,hJ]
  linarith

namespace General.Representation

universe u
attribute [local instance] quotientUnderlying

variable {K : PointedBase.{u}} (L : Representation K)
    [CompactSpace K.S.carrier] [ContractibleSpace L.Y.carrier]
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
    {F V E : Type*} [Fintype F] [Fintype V] [Fintype E]
    [Nonempty F] {A : Triangulation (baseMetric Ω hΩ) F V E}
    (o : A.Oriented) (hA : A.Links)
    (g : Suspension.Equivariant K.PiOne (Canonical.cover K) L.Y)
    {T : KahlerTensor U} {C : SymmetricCurvature T} {r : ℕ}

include hp hK o hA hn in
theorem cartan_toledo (hr : 0 < r) (e : C.CartanFrame r) (hm : HomogeneousModel η hη hd T)
    (hg : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) g.val ∨
      ∀ p, Anti.At K.S.model L.Y.model g.val p) :
    |toledoInvariant L Ω hΩ η| ≤ r * (2 * (o.genus : ℝ) - 2) :=
  toledo_rank L Ω hΩ η hη hp hd hn hK
    (Curve.tangent_degree_cellular Ω hΩ o hA hn hK Ω hΩ) g (by positivity)
    (sectional_of_cartan η hη hd hr e hm) hg

include hp hK o hA hn in
theorem cartan_character_toledo (hr : 0 < r) (e : C.CartanFrame r) (hm : HomogeneousModel η hη hd T)
    (hg : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) g.val ∨
      ∀ p, Anti.At K.S.model L.Y.model g.val p)
    {G Z : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ChartedSpace Z G]
    [LieGroup 𝓘(ℝ,Z) ∞ G] [FiniteDimensional ℝ Z]
    (H : ToledoCharacter G Z η) (u : SmoothSections L) :
    |characterDegree L Ω hΩ η H u / H.q| ≤ r * (2 * (o.genus : ℝ) - 2) := by
  rw [character_toledo L Ω hΩ η hη hp hd H u hn]
  exact cartan_toledo L Ω hΩ η hη hp hd hn hK o hA g hr e hm hg

end General.Representation
end NonlinearBKNMorphism.ChernLu.Normal
