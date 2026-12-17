import ComplexFiberBundle.Geometry.HodgeVariation.HiggsChartContinuity


noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsEquation
open ComplexFiberBundle.Geometry.HodgeVariation.SobolevPoint
namespace ComplexFiberBundle.Geometry.HodgeVariation.HiggsHilbert
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

open LieAlgebra
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open Complex

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {Y : Type*} [TopologicalSpace Y] {C : GroupFrame G L n} {P : Principal C j Y}


variable {s : Finset (Disc j)}

lemma value_solution (H : FixedPair P) (hs : Covers s) (i : ι) (z : ℂ)
    (S : CurveSolution P) :
    C.B.equivFun (H.phi i z) + value P hs true i z (embed P s (increment H S)) =
      C.B.equivFun (S.phi i z) := by
  rw [value_embed,← map_add]
  exact congrArg C.B.equivFun (coefficient_increment H S i z)

lemma value_cocycle (H : FixedPair P) (hs : Covers s) (i : ι) (z : ℂ)
    (v : (linearPart H).ker) :
    value P hs true i z (embed P s v.val) = C.B.equivFun ((kernelEquiv H v).val.2 i z) :=
  value_embed P hs true i z v.val

/-- Compactness provides a finite system of charts. Its Hilbert completion
simultaneously supports the two coefficients at every chart point, and
the two transitions extend by density to the entire completion. -/
theorem global_hilbert_evaluation [CompactSpace X] (P : Principal C j Y) :
    ∃ s : Finset (Disc j), ∃ hs : Covers s,
      Nonempty (InnerProductSpace ℂ (Space P s)) ∧ CompleteSpace (Space P s) ∧
      Function.Injective (embed P s) ∧ DenseRange (embed P s) ∧
      (∀ b i z, ∃! e : Space P s →L[ℂ] (Fin n → ℂ), ∀ v : smoothPairs P,
        e (embed P s v) = C.B.equivFun (pairEntry P b v i z)) ∧
      (∀ b i z, z ∉ (j.e i).target → value P hs b i z = 0) ∧
      (∀ b i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
        value P hs b i (j.e i x) =
          (transfer P b i k x).comp (value P hs b k (j.e k x))) ∧
      (∀ b i (u : Space P s),
        ContinuousOn (fun z => value P hs b i z u) (j.e i).target) ∧
      ∀ (H : FixedPair P) (i : ι) (z : ℂ),
        (∀ S : CurveSolution P,
          C.B.equivFun (H.phi i z) + value P hs true i z (embed P s (increment H S)) =
          C.B.equivFun (S.phi i z)) ∧
        ∀ v : (linearPart H).ker,
          value P hs true i z (embed P s v.val) = C.B.equivFun ((kernelEquiv H v).val.2 i z) := by
  obtain ⟨s,hs⟩ := Disc.cover j
  let : InnerProductSpace ℂ (localSpace n) := inferInstance
  let : InnerProductSpace ℂ (Ambient n s) := inferInstance
  exact ⟨s,hs,⟨inferInstance⟩,inferInstance,embed_injective P hs,dense_embed P s,
    exists_eval P hs,value_off P hs,value_glue P hs,value_continuous P hs,
    fun H i z => ⟨value_solution H hs i z,value_cocycle H hs i z⟩⟩

end ComplexFiberBundle.Geometry.HodgeVariation.HiggsHilbert
end
