import ComplexFiberBundle.Geometry.HodgeVariation.SectionSubsequence
import ComplexFiberBundle.Geometry.HodgeVariation.SeparatedSequence
import ComplexFiberBundle.Geometry.HodgeVariation.CompactLpOverlap
import ComplexFiberBundle.Geometry.HodgeVariation.DiskArrayDomains
import ComplexFiberBundle.Geometry.HodgeVariation.LocalPlanarRellich
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
noncomputable section
open Set Filter LieAlgebra MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J}



open LinearizedHodge RotateSemiharmonicLift.HiggsData

open PlanarDolbeault OrbitDefect.CompactJet

/-- Choose a uniformly locally bounded sequence of smooth sections
without changing either the Dolbeault derivative or the Higgs bracket.
No assumption on infinitesimal automorphisms is required. -/
theorem bounded_sections [CompactSpace X] (P : HiggsData J)
    (s : ℕ → Sec J) (a : ℕ → Bar J)
    (ha : ∀ n i z, z ∈ (j.e i).target → DbarAt ((s n).val i) z ((a n).val i z))
    (hb : ∀ i K, IsCompact K → K ⊆ (j.e i).target → ∀ l, ∃ C : ℝ, ∀ n,
      lpNorm (fun z => (Module.finBasis ℂ L).coord l ((a n).val i z)) 2 (volume.restrict K) ≤ C ∧
      lpNorm (fun z => (Module.finBasis ℂ L).coord l ⁅higgsPart P i z,(s n).val i z⁆)
        2 (volume.restrict K) ≤ C) :
    ∃ t : ℕ → Sec J, (∀ n i z, z ∈ (j.e i).target →
      DbarAt ((t n).val i) z ((a n).val i z) ∧
      ⁅higgsPart P i z,(t n).val i z⁆ = ⁅higgsPart P i z,(s n).val i z⁆) ∧
      ∀ i K, IsCompact K → K ⊆ (j.e i).target → ∀ l, ∃ C : ℝ, ∀ n,
        lpNorm (fun z => (Module.finBasis ℂ L).coord l ((t n).val i z))
          2 (volume.restrict K) ≤ C := by
  obtain ⟨k,i,W,_,hW,_,_,_,hw,hcov⟩ := compact_domains j
  have hw' (b) : IsCompact (W b) := isCompact_iff_compactSpace.mpr (hW b)
  have hN : ∃ C : ℝ, ∀ n, ∃ v ∈ flatSections P, sectionMass i W (s n - v) ≤ C := by
    by_contra h
    obtain ⟨u,φ,c,hc,hu,hk,hsep⟩ := separated_sequence (flatSections P) (sectionMass i W)
      (mass_scale i W) s h
    have hbound := compact_L2_change u i W hw' hw hcov
      (fun b l n => (mass_entry i W (u n) b l).trans_eq (hu n))
    let e := Module.finBasis ℂ L
    have hdec (m : ι) (K : Set ℂ) (hK : IsCompact K) (hm : K ⊆ (j.e m).target) (l) :
        Tendsto (fun n => lpNorm (dbar (fun z => e.coord l ((u n).val m z)))
          2 (volume.restrict K)) atTop (𝓝 0) ∧
        Tendsto (fun n => lpNorm (fun z => e.coord l ⁅higgsPart P m z,(u n).val m z⁆)
          2 (volume.restrict K)) atTop (𝓝 0) := by
      obtain ⟨_,h'⟩ := hb m K hK hm l
      exact decay_of_observations P s u a ha φ c hc hk m K hK hm (e.coord l) h'
    choose D hD hWD hd using fun b =>
      exists_compact_between (hw' b) (j.e (i b)).open_target (hw b)
    obtain ⟨σ,g,hσ,hg,ht⟩ := finite_section_selection u i D (by
      intro b l σ hσ
      refine local_rellich (j.e (i b)).target (D b) (j.e (i b)).open_target
        (hD b) (hd b) (fun n z => e.coord l ((u (σ n)).val (i b) z)) ?_ ?_ ?_
      · exact fun n z hz => (u (σ n)).property.2.1 _ z hz _
      · intro K hK hs
        obtain ⟨B,hB⟩ := hbound _ K hK hs l
        exact ⟨B,fun n => hB (σ n)⟩
      · exact fun K hK hs => (hdec _ K hK hs l).1.comp hσ.tendsto_atTop)
    obtain ⟨v,hv,hlim⟩ := mass_limit_kernel P (u ∘ σ) i W D hD hw' hWD hd hcov g hg ht
      (fun b l => (hdec _ _ (hD b) (hd b) l).2.comp hσ.tendsto_atTop)
    obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).exists
    exact (hsep (σ n) v hv).not_gt hn
  obtain ⟨C,h⟩ := hN
  choose v hv hv' using h
  let t := fun n => s n - v n
  refine ⟨t,?_,compact_L2_change_bound t i W hw' hw hcov C
    (fun b l n => (mass_entry i W (t n) b l).trans (hv' n))⟩
  intro n m z hz
  have hn : s n - t n ∈ flatSections P := by dsimp only [t]; rw [sub_sub_cancel]; exact hv n
  exact flat_subtract _ _ hn m z hz (ha n m z hz)


end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
