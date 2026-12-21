import NonlinearBKNMorphism.Analysis.ChernLu.CurveIntegral
import NonlinearBKNMorphism.Analysis.ChernLu.DiskPinching
import NonlinearBKNMorphism.Analysis.ChernLu.ToledoInvariant

/-!
# Signed Toledo estimates on a hyperbolic curve

The section bounds use the Gaussian curvature of the given metric and
the degree of the holomorphic tangent line. In the contractible case
all sections compute one invariant. Pointwise polydisk data suffice for
the rank form of the estimate.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.General.Representation

open Bochner Schwarz NonlinearHodge.PaperGeometry
open MeasureTheory
open scoped Manifold Topology ContDiff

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
    (hn : Module.finrank ℂ K.S.model = 1) {genus : ℕ}
    (hK : ∀ s, gaussian Ω hΩ s = -1)
    (he : Curve.tangentDegree Ω hΩ hn = 2 - 2 * genus)

include hp hd hn hη hK he in
/-- Corollary 3.23. The second assertion only assumes that the smooth
section lifts to an antiholomorphic map on the path cover. -/
theorem sectional_milnor_wood {κ : ℝ} (hk : 0 < κ) (hc : sectionalBound η hη κ) :
    (∀ u : SectionsOf L, 0 ≤ number L Ω hΩ η u.val ∧
      number L Ω hΩ η u.val ≤ (genus - 1) / κ) ∧
    (∀ u : SmoothSections L, (∀ p, Anti.At K.S.model L.Y.model
      ((suspension L).lift ⟨u.map,u.right⟩).val p) →
      -((genus - 1 : ℝ) / κ) ≤ number L Ω hΩ η u ∧ number L Ω hΩ η u ≤ 0) := by
  have hvol := Curve.area_of_degree Ω hΩ hn hK he
  have hb := cotangent_of_gaussian Ω hΩ hn (μ := -1) (fun s => (hK s).symm.le)
  exact ⟨fun u => holomorphic_bound L Ω hΩ η hη hp hd hn hvol hb u hk hc,
    fun u => (number_bounds L Ω hΩ η hη hp hd hn hvol hb u hk hc).2⟩

variable [ContractibleSpace L.Y.carrier]
    (g : Suspension.Equivariant K.PiOne (Canonical.cover K) L.Y)

include hp hd hn hη hK he in
/-- The Milnor–Wood inequality for an equivariant map of either type
under the sectional pinching bound. -/
theorem toledo_rank {r : ℝ} (hr : 0 < r)
    (hc : sectionalBound η hη (1 / (2 * r)))
    (hg : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) g.val ∨
      ∀ p, Anti.At K.S.model L.Y.model g.val p) :
    |toledoInvariant L Ω hΩ η| ≤ r * (2 * genus - 2) := by
  have hvol := Curve.area_of_degree Ω hΩ hn hK he
  have hb := cotangent_of_gaussian Ω hΩ hn (μ := -1) (fun s => (hK s).symm.le)
  obtain ⟨τ,⟨hτ,hb'⟩,_⟩ :=
    toledo_of_contractible L g Ω hΩ η hη hp hd hn hvol hb hr hc hg
  rw [← toledo_compute L Ω hΩ η hη hp hd hn (descended L g hg),hτ]
  exact hb'

include hp hd hn hη hK he in
/-- Remark 3.24 under the tangent-space decomposition into orthogonal
disk directions. The estimate uses the computed pinching constant. -/
theorem toledo_polydisk {r : ℕ} (hr : 0 < r)
    (h : ∀ y v, DiskDirections (Kahler.rawTensor η hη hd y) r v)
    (hg : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) g.val ∨
      ∀ p, Anti.At K.S.model L.Y.model g.val p) :
    |toledoInvariant L Ω hΩ η| ≤ r * (2 * (genus : ℝ) - 2) :=
  toledo_rank L Ω hΩ η hη hp hd hn hK he g (by positivity)
    (sectional_of_disks η hη hd hr h) hg

end NonlinearBKNMorphism.ChernLu.Normal.General.Representation
