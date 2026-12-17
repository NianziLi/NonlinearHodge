import ComplexFiberBundle.Geometry.HodgeVariation.CartanAdjointModel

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

open private ksym from ComplexFiberBundle.Algebra.LieGroups.CompactFormPolarRetraction

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [ConnectedSpace G] {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
  {L : ComplexLieChart e} {K : Subgroup G}

/-- The genuine Killing pairing in the Dolbeault chart and the compact
conjugation associated with the original subgroup of the reduction. -/
theorem cartan_real_algebra (σ : Isom.Cartan L K) (ss : SemisimpleGroup G) :
    let Λ := LieCharts.ofComplex e L
    let H := Λ.dolbeaultCharts
    let hg := Λ.complexSemisimple ss
    letI : LieRing (Coord d) := hg.chartRing
    letI : LieAlgebra ℂ (Coord d) := hg.chartAlgebra
    ∃ pair : Coord d ≃ₗ[ℂ] (Coord d →ₗ[ℂ] ℂ),
      ∃ cartan : Coord d ≃ₛₗ[starRingEnd ℂ] Coord d,
        (∀ v : Coord d, -cartan v = σ.adjoint v) ∧
        (∀ u v : Coord d, pair u v = ∑ k, (Module.finBasis ℂ (Coord d)).coord k
          ⁅u,⁅v,(Module.finBasis ℂ (Coord d)) k⁆⁆) ∧
        (∀ u v : Coord d, pair u v = pair v u) ∧
        (∀ u v w : Coord d, pair ⁅u,v⁆ w + pair v ⁅u,w⁆ = 0) ∧
        (∀ u : Coord d, cartan (cartan u) = u) ∧
        (∀ u v : Coord d, cartan ⁅u,v⁆ = ⁅cartan u,cartan v⁆) ∧
        (∀ u v : Coord d, pair (cartan u) (cartan v) = (starRingEnd ℂ) (pair u v)) ∧
        (∀ u : Coord d, u ≠ 0 → 0 < (pair u (-cartan u)).re) ∧
        (∀ (g : G) (u v : Coord d), pair (adjointAt H 1 g u) (adjointAt H 1 g v) = pair u v) ∧
        (∀ g ∈ K, ∀ u, cartan (adjointAt H 1 g u) = adjointAt H 1 g (cartan u)) := by
  intro Λ H hg
  obtain ⟨B,C,hbr,hI,hs,hl,he,hp,hfix,had,hG,hK⟩ := CompactAdjoint.fixed_killing Λ ss K σ.1
  let C' : Coord d →L[ℝ] Coord d := C
  have hI' (x : Coord d) : C' (Complex.I • x) = -(Complex.I • C' x) := hI x
  have hf' (x : Coord d) (hx : Isom.Cartan.real L K x) : C' x = x := hfix x hx
  have hc : (fun v => -C' v) = σ.adjoint := by
    apply σ.unique
    intro x y hx hy
    rw [map_add C',hI',hf' x hx,hf' y hy]
    abel
  have hce (v : Coord d) : -C' v = σ.adjoint v := congrFun hc v
  have hlin (a : ℂ) (v : Coord d) : C' (a • v) = conj a • C' v := by
    apply neg_injective
    rw [hce,(σ.adjoint_laws ss).2.2,← hce,smul_neg]
  let D : Coord d →ₛₗ[starRingEnd ℂ] Coord d :=
    { toFun := C'
      map_add' := fun x y => map_add C' x y
      map_smul' := hlin }
  let cartan : Coord d ≃ₛₗ[starRingEnd ℂ] Coord d := LinearEquiv.ofInvolutive D hs
  let B' : Coord d →L[ℂ] Op (Coord d) := B
  have hp' : ∀ x : Coord d, x ≠ 0 → 0 < (kForm B' x (-C' x)).re := hp
  obtain ⟨pair,hpair⟩ := CompactAdjoint.killing_equiv B' C' hp'
  have hpair' (u v : Coord d) : pair u v = kForm B' u v := hpair u v
  have hb (u v : Coord d) : tangentBracket H 1 u v = B' u v := hbr u v
  refine ⟨pair,cartan,hce,?_,?_,?_,hs,?_,?_,?_,?_,hK⟩
  · intro u v
    rw [hpair']
    apply Eq.trans (CompactAdjoint.killing_coords B' u v)
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg ((Module.finBasis ℂ (Coord d)).coord k) ((hb u _).trans
      (congrArg (B' u) (hb v _))).symm
  · intro u v
    rw [hpair,hpair,ksym]
  · intro u v w
    change pair (tangentBracket H 1 u v) w + pair v (tangentBracket H 1 u w) = _
    erw [hb u v,hb u w,hpair',hpair']
    exact had u v w
  · intro u v
    change cartan (tangentBracket H 1 u v) = tangentBracket H 1 (cartan u) (cartan v)
    exact (congrArg cartan (hb u v)).trans ((hl u v).trans (hb (cartan u) (cartan v)).symm)
  · intro u v
    rw [hpair,hpair]
    exact he u v
  · intro u hu
    rw [hpair]
    exact hp u hu
  · intro g u v
    exact (hpair (adjointAt H 1 g u) (adjointAt H 1 g v)).trans
      ((hG g u v).trans (hpair u v).symm)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
