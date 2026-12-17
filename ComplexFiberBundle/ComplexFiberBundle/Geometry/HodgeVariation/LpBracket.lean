import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.OpenPos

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
    {j : CurveAtlas X ι} {J : AdjointFrames j L}

open LinearizedHodge RotateSemiharmonicLift.HiggsData

namespace StrongLimit

lemma tendsto_measure {K : Set ℂ} (hK : IsCompact K) {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ m, ContinuousOn (f m) K) (hg : ContinuousOn g K)
    (hc : Tendsto (fun m => lpNorm (f m - g) 2 (volume.restrict K)) atTop (𝓝 0)) :
    TendstoInMeasure (volume.restrict K) f atTop g := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hi (m) : MemLp (f m - g) 2 (volume.restrict K) := by
    have hd : ContinuousOn (f m - g) K := (hf m).sub hg
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hd
    apply MemLp.of_bound (hd.aestronglyMeasurable hK.measurableSet) C
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hC x hx
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc
  rw [ENNReal.ofReal_zero] at ht
  exact ht.congr (fun m => ofReal_lpNorm (hi m))

/-- A finite number of coordinate tests may be made pointwise on
one full-measure set, along the same strictly increasing subsequence. -/
lemma common_seq {α : Type*} {μ : Measure ℂ} {F : α → ℕ → ℂ → ℂ} {G : α → ℂ → ℂ}
    (h : ∀ a, TendstoInMeasure μ (F a) atTop (G a)) (S : Finset α) :
    ∃ p : ℕ → ℕ, StrictMono p ∧
      ∀ᵐ z ∂μ, ∀ a ∈ S, Tendsto (fun m => F a (p m) z) atTop (𝓝 (G a z)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨id,strictMono_id,Eventually.of_forall fun z a ha => (Finset.notMem_empty a ha).elim⟩
  | @insert a S _ ih =>
      obtain ⟨p,hp,h₁⟩ := ih
      have ht : TendstoInMeasure μ (fun m => F a (p m)) atTop (G a) :=
        fun ε hε => (h a ε hε).comp hp.tendsto_atTop
      obtain ⟨q,hq,h₂⟩ := ht.exists_seq_tendsto_ae
      refine ⟨p ∘ q,hp.comp hq,?_⟩
      filter_upwards [h₁,h₂] with z hz hw b hb
      rcases Finset.mem_insert.mp hb with rfl | h
      · exact hw
      exact (hz b h).comp hq.tendsto_atTop

lemma coord_sum (l : L →ₗ[ℂ] ℂ) (x : L) :
    l x = ∑ k, (Module.finBasis ℂ L).coord k x * l (Module.finBasis ℂ L k) := by
  conv_lhs => rw [← (Module.finBasis ℂ L).sum_repr x]
  simp only [map_sum,map_smul,smul_eq_mul]
  rfl

lemma ext_coord {x y : L} (h : ∀ l, (Module.finBasis ℂ L).coord l x =
    (Module.finBasis ℂ L).coord l y) : x = y := by
  apply (Module.finBasis ℂ L).repr.injective
  exact Finsupp.ext h

lemma lp_seq {K : Set ℂ} (hK : IsCompact K) (s : ℕ → ℂ → L) (f : ℂ → L)
    (hs : ∀ m, ∀ l : L →ₗ[ℂ] ℂ, ContinuousOn (fun z => l (s m z)) K)
    (hf : ∀ l : L →ₗ[ℂ] ℂ, ContinuousOn (fun z => l (f z)) K)
    (hc : ∀ l, Tendsto (fun m => lpNorm (fun z =>
      (Module.finBasis ℂ L).coord l (s m z - f z)) 2 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ᵐ z ∂(volume.restrict K), ∀ l : L →ₗ[ℂ] ℂ,
      Tendsto (fun m => l (s (p m) z)) atTop (𝓝 (l (f z))) := by
  let e := Module.finBasis ℂ L
  have h (l) : TendstoInMeasure (volume.restrict K) (fun m z => e.coord l (s m z))
      atTop (fun z => e.coord l (f z)) := by
    apply tendsto_measure hK (fun m => hs m _) (hf _)
    simpa only [map_sub,Pi.sub_def] using hc l
  obtain ⟨p,hp,hz⟩ := common_seq h Finset.univ
  refine ⟨p,hp,?_⟩
  filter_upwards [hz] with z h' l
  rw [show (fun m => l (s (p m) z)) = _ from funext fun m => coord_sum l (s (p m) z),
    coord_sum l (f z)]
  exact tendsto_finsetSum _ fun k _ => (h' k (Finset.mem_univ _)).mul_const _

end StrongLimit

open StrongLimit

theorem bracket_zero_of_lp (P : HiggsData J) (s : ℕ → Sec J) (i : ι) (K : Set ℂ)
    (hK : IsCompact K) (hi : K ⊆ (j.e i).target) (f : ℂ → L)
    (hf : ∀ l : L →ₗ[ℂ] ℂ, ContinuousOn (fun z => l (f z)) K)
    (hc : ∀ l, Tendsto (fun m => lpNorm (fun z =>
      (Module.finBasis ℂ L).coord l ((s m).val i z - f z)) 2 (volume.restrict K)) atTop (𝓝 0))
    (hb : ∀ l, Tendsto (fun m => lpNorm (fun z =>
      (Module.finBasis ℂ L).coord l ⁅higgsPart P i z,(s m).val i z⁆) 2 (volume.restrict K))
      atTop (𝓝 0)) :
    ∀ z ∈ interior K, ⁅higgsPart P i z,f z⁆ = 0 := by
  let e := Module.finBasis ℂ L
  have hs (m : ℕ) (l : L →ₗ[ℂ] ℂ) :
      ContinuousOn (fun z => l ((s m).val i z)) K :=
    fun z hz => ((s m).property.2.1 i z (hi hz) l).continuousAt.continuousWithinAt
  have bcont (u : ℂ → L) (hu : ∀ l : L →ₗ[ℂ] ℂ, ContinuousOn (fun z => l (u z)) K)
      (l : L →ₗ[ℂ] ℂ) : ContinuousOn (fun z => l ⁅higgsPart P i z,u z⁆) K := by
    let A := fun z => l.comp (bracketLin L (higgsPart P i z))
    change ContinuousOn (fun z => A z (u z)) K
    rw [show (fun z => A z (u z)) = _ from funext fun z => coord_sum (A z) (u z)]
    apply continuousOn_finsetSum
    intro k _
    apply (hu (e.coord k)).mul
    intro z hz
    exact ((q_form P).2.1 i z (hi hz)
      (l.comp ((bracketLin L).flip (e k)))).continuousAt.continuousWithinAt
  obtain ⟨p,hp,ht⟩ := lp_seq hK (fun m => (s m).val i) f hs hf hc
  intro z hz
  apply ext_coord
  intro l
  rw [map_zero]
  let B := fun m w => e.coord l ⁅higgsPart P i w,(s (p m)).val i w⁆
  have h : TendstoInMeasure (volume.restrict K) B atTop (fun _ => 0) := by
    apply tendsto_measure hK (fun m => bcont _ (hs (p m)) _) continuousOn_const
    simpa only [Pi.sub_def,sub_zero,e,Function.comp_def] using (hb l).comp hp.tendsto_atTop
  obtain ⟨q,hq,hq'⟩ := h.exists_seq_tendsto_ae
  have he : (fun w => e.coord l ⁅higgsPart P i w,f w⁆) =ᵐ[volume.restrict K] fun _ => 0 := by
    filter_upwards [ht,hq'] with w hw hw'
    exact tendsto_nhds_unique ((hw ((e.coord l).comp
      (bracketLin L (higgsPart P i w)))).comp hq.tendsto_atTop) hw'
  exact Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset interior_subset he) isOpen_interior
    ((bcont f hf _).mono interior_subset) continuousOn_const hz

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
