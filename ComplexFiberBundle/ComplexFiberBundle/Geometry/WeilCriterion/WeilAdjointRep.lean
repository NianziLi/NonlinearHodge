import ComplexFiberBundle.Geometry.WeilCriterion.WeilActionModel
import ComplexFiberBundle.Algebra.LieGroups.SemisimpleAdjointCovering
import ComplexFiberBundle.Geometry.Mabuchi.TorusCentralQuotient

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.Weil
open NonlinearHodge.PaperGeometry.FlatCharts
open NzLean.Arithmetic.AssociatedTau hiding infinitesimal
open NzLean.ComplexGeometry.HolomorphicTau
open ComplexFiberBundle.Algebra.LieAlgebras
namespace ComplexFiberBundle.Geometry.WeilCriterion.CentralProduct
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable (G : ComplexManifold.{0}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]

local notation "V" => G.model
local notation "H" => G.carrier
local notation "IG" => 𝓘(ℂ,G.model)
local notation "EndV" => (G.model →L[ℂ] G.model)
local notation "Ad" => PrincipalGeometry.adjointTangent G
local notation "dAd" => mfderiv IG 𝓘(ℂ,EndV) (PrincipalGeometry.adjointTangent G) (1 : G.carrier)
open NzLean.Algebra.SemisimpleAdjointCovering
open private infinitesimal representation representation_holomorphic representation_mfderiv representation_preserves
  from ComplexFiberBundle.Algebra.LieGroups.SemisimpleAdjointCovering

theorem actualAdjoint :
    ∃ ρ : H →* EndV, (∀ g, ρ g = Ad g) ∧ MDifferentiable IG 𝓘(ℂ,EndV) ρ ∧
      ∀ (g : H) (v : V), dAd (Ad g v) = ((Ad g).comp (dAd v)).comp (Ad g⁻¹) := by
  let _ : IsTopologicalGroup H := topologicalGroup_of_lieGroup IG ∞
  refine ⟨representation G,fun _ => rfl,representation_holomorphic G,?_⟩
  intro g v
  have hd : dAd = infinitesimal G := representation_mfderiv G
  rw [hd]
  apply ContinuousLinearMap.ext
  intro w
  have eq := representation_preserves G g v (representation G g⁻¹ w)
  have hw : representation G g (representation G g⁻¹ w) = w := by
    change (representation G g * representation G g⁻¹) w = w
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [hw] at eq
  exact eq.symm

omit [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] in
private lemma scalarHol {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (g : H) (l : E →ₗ[ℂ] ℂ)
    {u : H → E} (hu : MDifferentiable IG 𝓘(ℂ,E) u) :
    ScalarAt G g (fun b => l (u b)) := by
  apply Associated.complexSmooth
  filter_upwards [(frame G g).open_target.mem_nhds ((frame G g).map_source (here G g))] with z hz
  exact l.toContinuousLinearMap.differentiableAt.comp z
    (mdifferentiableAt_iff_differentiableAt.mp ((hu _).comp z (Associated.backHol hz)))

omit [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] in
def sourceRep (ρ : H →* EndV) (hol : MDifferentiable IG 𝓘(ℂ,EndV) ρ) : HolRep G V where
  act g := (ρ g).toLinearMap
  atOne v := by change ρ 1 v = v; rw [map_one]; rfl
  atMul g h v := by change ρ (g * h) v = _; rw [map_mul]; rfl
  hol g v l := by
    apply scalarHol G g l
    intro h
    exact (hol h).clm_apply mdifferentiableAt_const

def targetRep (ρ : H →* EndV) (hol : MDifferentiable IG 𝓘(ℂ,EndV) ρ) (r : ℕ) :
    HolRep G (EndV × (Fin r → ℂ)) where
  act g :=
    { toFun := fun z => (((ρ g).comp z.1).comp (ρ g⁻¹), z.2)
      map_add' := by
        intro x y
        apply Prod.ext
        · apply ContinuousLinearMap.ext
          intro v
          exact map_add (ρ g) (x.1 (ρ g⁻¹ v)) (y.1 (ρ g⁻¹ v))
        · rfl
      map_smul' := by
        intro a x
        apply Prod.ext
        · apply ContinuousLinearMap.ext
          intro v
          exact map_smul (ρ g) a (x.1 (ρ g⁻¹ v))
        · rfl }
  atOne z := by
    change (((ρ 1).comp z.1).comp (ρ (1 : H)⁻¹), z.2) = z
    rw [inv_one,map_one]
    rfl
  atMul g h z := by
    change (((ρ (g*h)).comp z.1).comp (ρ (g*h)⁻¹), z.2) = _
    rw [mul_inv_rev,map_mul,map_mul]
    rfl
  hol g z l := by
    apply scalarHol G g l
    intro h
    have hi : MDifferentiableAt IG IG (fun y : H => y⁻¹) h :=
      (contMDiff_inv IG ⊤).mdifferentiable (by simp) h
    exact mdifferentiableAt_prod_module_iff _ |>.mpr
      ⟨((hol h).clm_comp (mdifferentiableAt_const (c := z.1))).clm_comp
        ((hol _).comp _ hi),mdifferentiableAt_const⟩

end ComplexFiberBundle.Geometry.WeilCriterion.CentralProduct
end
