import ComplexFiberBundle.Geometry.HodgeVariation.CartanUnitaryAlgebra
import ComplexFiberBundle.Geometry.HodgeVariation.CartanFixedVelocity

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate
open NonlinearHodge.PaperGeometry
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.Algebra.SemisimpleAdjointCovering
open NzLean.Algebra.CompactFormPolarRetraction
open ComplexFiberBundle.Algebra.LieGroups CartanConjugation
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace CompactAdjoint
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [ConnectedSpace G] (Λ : LieCharts G)

local notation "V" => Coord Λ.dim

/-- A simultaneous model for the actual adjoint map, its differential,
and the Dolbeault bracket in the prescribed coordinates. -/
theorem adjoint_model (ss : SemisimpleGroup G) :
    ∃ (F : G →* Op V) (B : V →L[ℂ] Op V) (U : Submodule ℝ V),
      RealForm B U ∧ Continuous F ∧ range F = identityAut B ∧
      Function.Injective B ∧
      (∀ g, adjointAt Λ.dolbeaultCharts 1 g = F g) ∧
      (∀ x y, tangentBracket Λ.dolbeaultCharts 1 x y = B x y) ∧
      HasFDerivAt (fun z => F ((Λ.coord 1).symm z)) B (Λ.coord 1 1) ∧
      ∀ x y, B (B x y) = B x * B y - B y * B x := by
  let := Λ.charts
  have := Λ.analytic
  have := Λ.countable
  let M := Λ.manifold
  let : Group M.carrier := inferInstanceAs (Group G)
  let : LieGroup 𝓘(ℂ,M.model) ⊤ M.carrier := Λ.analytic
  let : ConnectedSpace M.carrier := inferInstanceAs (ConnectedSpace G)
  have hss : SemisimpleAtIdentity M :=
    semisimpleIdentity M (show Semisimple V G from LieCharts.tangentSemisimple ss)
  obtain ⟨F,B,hF,hB,hF',hd,hr,_,hc,_,hi,_,_,hcomm⟩ := adjointCovering M hss
  obtain ⟨B',hB',hex,_⟩ := CompactIntegration.compactFormProductRetraction M hss
  have beq : B' = B := by
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    exact (hB' x y).trans (hB x y).symm
  subst B'
  obtain ⟨U,_,hu,_⟩ := hex
  have adj (g : G) : adjointAt Λ.dolbeaultCharts 1 g = F g := by
    rw [hF]
    exact Λ.dolbeaultAdjoint g
  have d : HasFDerivAt (fun z => F ((Λ.coord 1).symm z)) B (Λ.coord 1 1) := by
    have h := (hF' 1).hasMFDerivAt
    rw [hd] at h
    have hh : HasFDerivWithinAt (fun z => F ((Λ.coord 1).symm z)) B
        (Set.range (@id V)) (Λ.coord 1 1) := h.2
    rw [Set.range_id] at hh
    exact hasFDerivWithinAt_univ.mp hh
  refine ⟨F,B,U,hu,hc.1,hr,hi,adj,?_,d,hcomm⟩
  intro x y
  unfold tangentBracket
  simp_rw [adj]
  have dy := (ContinuousLinearMap.apply ℂ V y).hasFDerivAt.comp (Λ.coord 1 1) d
  exact DFunLike.congr_fun dy.fderiv x

open private k_invariant k_ad_invariant ksym in_aut from ComplexFiberBundle.Algebra.LieGroups.CompactFormPolarRetraction

/-- The positive Killing conjugation forced by the given compact subgroup
fixes every velocity of its curves. -/
theorem fixed_killing (ss : SemisimpleGroup G) (K : Subgroup G) (hk : IsCompact (K : Set G)) :
    ∃ (B : V →L[ℂ] Op V) (C : V →L[ℝ] V),
      (∀ x y, tangentBracket Λ.dolbeaultCharts 1 x y = B x y) ∧
      (∀ x, C (Complex.I • x) = -(Complex.I • C x)) ∧
      (∀ x, C (C x) = x) ∧
      (∀ x y, C (B x y) = B (C x) (C y)) ∧
      (∀ x y, kForm B (C x) (C y) = conj (kForm B x y)) ∧
      (∀ x, x ≠ 0 → 0 < (kForm B x (-C x)).re) ∧
      (∀ x, subgroupVelocity Λ.manifold K x → C x = x) ∧
      (∀ x y z, kForm B (B x y) z + kForm B y (B x z) = 0) ∧
      (∀ g x y, kForm B (adjointAt Λ.dolbeaultCharts 1 g x)
        (adjointAt Λ.dolbeaultCharts 1 g y) = kForm B x y) ∧
      ∀ g ∈ K, ∀ x, C (adjointAt Λ.dolbeaultCharts 1 g x) =
        adjointAt Λ.dolbeaultCharts 1 g (C x) := by
  obtain ⟨F,B,U,u,hf,hr,hi,had,hbr,hd,hcomm⟩ := adjoint_model Λ ss
  let A := F '' (K : Set G)
  have ha : A ⊆ identityAut B := hr ▸ Set.image_subset_range _ _
  have h1 : (1 : Op V) ∈ A := ⟨1,K.one_mem,map_one F⟩
  have hm : ∀ a ∈ A, ∀ b ∈ A, a*b ∈ A := by
    rintro _ ⟨g,hg,rfl⟩ _ ⟨h,hh,rfl⟩
    exact ⟨g*h,K.mul_mem hg hh,map_mul F g h⟩
  obtain ⟨C,hI,hs,hl,he,hp,hk'⟩ := invariant_conjugation u A (hk.image hf) h1 hm ha
  have hK (g : G) (hg : g ∈ K) (x : V) : C (F g x) = F g (C x) :=
    hk' (F g) ⟨g,hg,rfl⟩ x
  refine ⟨B,C,hbr,hI,hs,hl,he,hp,?_,k_ad_invariant B hcomm,?_,?_⟩
  · exact fun _ hx => fixed_velocity Λ K F B hd hi C hs hl hK hx
  · intro g x y
    rw [had]
    have h : F g ∈ identityAut B := hr ▸ Set.mem_range_self g
    obtain ⟨pt,R,_,htr,hrt⟩ := in_aut h
    exact k_invariant pt htr hrt x y
  · intro g hg x
    rw [had]
    exact hK g hg x

end CompactAdjoint

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
