import ComplexFiberBundle.Geometry.HodgeVariation.ChartL2Limit
import ComplexFiberBundle.Geometry.HodgeVariation.LpSectionTransition
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
import ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

noncomputable section
open Set Filter LieAlgebra MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
open ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel.StrongLimit

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {r : ℂ → ℂ}

variable (s : ℕ → ↥(forms J r)) (S : ι → ℂ → L)
  (hs : ∀ i, ChartL2Limit (j.e i).target (fun n => (s n).val i) (S i))
  (hS : ∀ i z, z ∈ (j.e i).target →
    ∀ l : L →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (S i w)) z)

include hs hS in
/-- Simultaneous almost everywhere convergence in all linear coordinates
on one compact set, after refining any prescribed subsequence. -/
private theorem limit_subseq (i : ι) {K : Set ℂ}
    (hK : IsCompact K) (hi : K ⊆ (j.e i).target) {p : ℕ → ℕ} (hp : StrictMono p) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∀ᵐ z ∂(volume.restrict K), ∀ l : L →ₗ[ℂ] ℂ,
      Tendsto (fun m => l ((s (p (q m))).val i z)) atTop (𝓝 (l (S i z))) := by
  apply lp_seq hK (fun n => (s (p n)).val i) (S i)
  · exact fun n l z hz => ((s (p n)).property.2.1 i z (hi hz) l).continuousAt.continuousWithinAt
  · exact fun l z hz => (hS i z (hi hz) l).continuousAt.continuousWithinAt
  intro l
  simp only [map_sub]
  exact ((hs i K hK hi ((Module.finBasis ℂ L).coord l)).2).comp hp.tendsto_atTop

include hS in
private theorem field_continuous (i k : ι) (l : L →ₗ[ℂ] ℂ) :
    ContinuousOn (fun z => l (J.g i k ((j.e i).symm z) (S k (overlap j i k z))))
      (overlap j i k).source := by
  let e := overlap j i k
  let m := fun z => l.comp (J.g i k ((j.e i).symm z)).toLinearMap
  change ContinuousOn (fun z => m z (S k (e z))) e.source
  rw [show (fun z => m z (S k (e z))) = _ from
    funext fun z => coord_sum (m z) (S k (e z))]
  apply continuousOn_finsetSum
  intro a _
  apply ContinuousOn.mul
  · have hc : ContinuousOn (fun z => (Module.finBasis ℂ L).coord a (S k z))
        (j.e k).target := fun z hz => (hS k z hz _).continuousAt.continuousWithinAt
    exact hc.comp e.continuousOn (fun _ hz => (j.e k).map_source hz.2)
  intro z hz
  have ht := J.hol i k ((j.e i).symm z) ((j.e i).map_target hz.1) hz.2 (Module.finBasis ℂ L a) l
  rw [(j.e i).right_inv hz.1] at ht
  exact ht.continuousAt.continuousWithinAt

include hs hS in
/-- One compact neighborhood and its image suffice to pass the exact
weighted transition equation to a continuous limit. -/
theorem chartLimit_transition (hr : Continuous r) (i k : ι) (x : X)
    (hx : x ∈ (j.e i).source) (hy : x ∈ (j.e k).source) :
    S i (j.e i x) = r (j.jac i k x) • J.g i k x (S k (j.e k x)) := by
  let e := overlap j i k
  have hm : j.e i x ∈ e.source := by
    refine ⟨(j.e i).map_source hx,?_⟩
    change (j.e i).symm (j.e i x) ∈ (j.e k).source
    rwa [(j.e i).left_inv hx]
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (e.open_source.mem_nhds hm)
  let K := Metric.closedBall (j.e i x) δ
  have hK : IsCompact K := isCompact_closedBall _ _
  have hxK : K ∈ 𝓝 (j.e i x) := Metric.closedBall_mem_nhds _ hδ
  have hi : K ⊆ (j.e i).target := fun z hz => (hsub hz).1
  have hV : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hsub)
  have hk : e '' K ⊆ (j.e k).target := by
    rintro _ ⟨z,hz,rfl⟩
    exact (j.e k).map_source (hsub hz).2
  obtain ⟨p,hp,h₁⟩ := limit_subseq s S hs hS i hK hi strictMono_id
  obtain ⟨q,hq,h₂⟩ := limit_subseq s S hs hS k hV hk hp
  have h₃ := transition_ae j i k hK.measurableSet hV.measurableSet hsub
    (show MapsTo e K (e '' K) from fun z hz => mem_image_of_mem _ hz) h₂
  let T := fun z => J.g i k ((j.e i).symm z)
  apply ext_coord
  intro a
  let l := (Module.finBasis ℂ L).coord a
  have he : (fun z => l (S i z)) =ᵐ[volume.restrict K]
      fun z => r (deriv e z) * l (T z (S k (e z))) := by
    filter_upwards [h₁,h₃,ae_restrict_mem hK.measurableSet] with z hz hw hzK
    let m := l.comp (T z).toLinearMap
    refine tendsto_nhds_unique ((hz l).comp hq.tendsto_atTop)
      (((hw m).const_mul (r (deriv e z))).congr ?_)
    intro n
    have ez := hsub hzK
    have h := (s (p (q n))).property.2.2 i k ((j.e i).symm z)
      ((j.e i).map_target ez.1) ez.2
    unfold CurveAtlas.jac at h
    rw [(j.e i).right_inv ez.1] at h
    have eq := congrArg l h
    rw [map_smul,smul_eq_mul] at eq
    exact eq.symm
  have hc : ContinuousOn (fun z => r (deriv e z) * l (T z (S k (e z)))) e.source := by
    refine ContinuousOn.mul ?_ (field_continuous (J := J) S hS i k l)
    intro z hz
    exact (hr.continuousAt.comp (overlap_analytic j i k z hz).deriv.continuousAt).continuousWithinAt
  have hl : ContinuousOn (fun z => l (S i z)) K :=
    fun z hz => (hS i z (hi hz) l).continuousAt.continuousWithinAt
  have eq := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset interior_subset he)
    isOpen_interior (hl.mono interior_subset) (hc.mono (interior_subset.trans hsub))
    (mem_interior_iff_mem_nhds.mpr hxK)
  change l (S i (j.e i x)) = r (j.jac i k x) *
    l (J.g i k ((j.e i).symm (j.e i x)) (S k (j.e k ((j.e i).symm (j.e i x))))) at eq
  rw [(j.e i).left_inv hx] at eq
  rw [map_smul,smul_eq_mul]
  exact eq

/-- Local smooth limits of sections of the same tensor type glue to a
section. This includes adjoint sections and their (0,1)- and (1,0)-forms. -/
theorem chartLimit_glue (hr : Continuous r)
    (s : ℕ → ↥(forms J r)) (S : ι → ℂ → L)
    (hs : ∀ i, ChartL2Limit (j.e i).target (fun n => (s n).val i) (S i))
    (hS : ∀ i z, z ∈ (j.e i).target →
      ∀ l : L →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (S i w)) z) :
    ∃ t : ↥(forms J r), ∀ i z, z ∈ (j.e i).target → t.val i z = S i z := by
  let u := fun i => (j.e i).target.indicator (S i)
  have hu (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) : u i z = S i z :=
    indicator_of_mem hz _
  refine ⟨⟨u,fun i z hz => indicator_of_notMem hz _,?_,?_⟩,hu⟩
  · intro i z hz l
    apply (hS i z hz l).congr_of_eventuallyEq
    filter_upwards [(j.e i).open_target.mem_nhds hz] with w hw
    exact congrArg l (hu i w hw)
  intro i k x hi hk
  rw [hu i _ ((j.e i).map_source hi),hu k _ ((j.e k).map_source hk)]
  exact chartLimit_transition s S hs hS hr i k x hi hk

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
