import NonlinearBKNMorphism.Geometry.HarmonicMetrics.GroupHarmonicMetric
import NonlinearBKNMorphism.Analysis.HarmonicMaps.InvariantHadamardQuotient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open NonlinearHodge.PaperGeometry TopologicalSpace ChartedSpace Filter Set
open scoped Manifold ContDiff Topology BigOperators
open ComplexFiberBundle.Algebra.LieGroups
open NzLean.Algebra.RealFormDifferentialExtension (differential coordMap unitCoord)
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

namespace NzLean.NonlinearHarmonicMetrics.Definition515

universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace CompactFormComparison


variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A smooth curve in any given chart domain with arbitrary initial velocity.
The sine reparametrization keeps the whole curve inside a short segment. -/
theorem shortCurve {U : Set X} {x : X} (h : U ∈ 𝓝 x) (v : X) :
    ∃ a : ℝ → X, a 0 = x ∧ (∀ t, a t ∈ U) ∧ ContDiff ℝ ∞ a ∧ HasDerivAt a v 0 := by
  let l : ℝ → X := fun t => x + t • v
  have hl : HasDerivAt l v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hz : l 0 = x := by simp [l]
  have hn : l ⁻¹' U ∈ 𝓝 (0 : ℝ) := hl.continuousAt (by rwa [hz])
  obtain ⟨r,hr,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  let a : ℝ → ℝ := fun t => r * Real.sin (t/r)
  have ha : a 0 = 0 := by simp [a]
  have hd : HasDerivAt a 1 0 := by
    simpa [a,hr.ne'] using (((hasDerivAt_id' (0 : ℝ)).div_const r).sin.const_mul r)
  refine ⟨l ∘ a,by rw [Function.comp_apply,ha,hz],fun t => hu ?_,?_,?_⟩
  · change dist (a t) (0 : ℝ) ≤ r
    rw [dist_zero_right,Real.norm_eq_abs,show a t = _ from rfl,abs_mul,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (Real.abs_sin_le_one _)
  · unfold a l
    fun_prop
  · simpa only [one_smul] using
      ((show HasDerivAt l v (a 0) by rwa [ha]).scomp (0 : ℝ) hd)

variable (G : ComplexManifold.{u}) [NormedSpace ℝ G.model] [Group G.carrier]
    (K : Subgroup G.carrier) [ChartedSpace X K]

private theorem inclusion_deriv (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype) :
    HasFDerivAt (coordMap X G.model K.subtype) (differential X G.model K.subtype)
      (unitCoord X K) := by
  have h := (contMDiffAt_iff.mp (hi 1)).2
  rw [modelWithCornersSelf_coe,Set.range_id,contDiffWithinAt_univ] at h
  exact (h.differentiableAt (by simp)).hasFDerivAt

/-- Every subgroup tangent vector is represented by a globally smooth
ambient curve with values in the subgroup. -/
theorem velocity [IsManifold 𝓘(ℝ,X) ∞ K]
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype) (v : X) :
    subgroupVelocity G K (differential X G.model K.subtype v) := by
  let i := chartAt X (1 : K)
  have hx : (1 : K) ∈ i.source := mem_chart_source X _
  obtain ⟨a,h0,ha,hc,hd⟩ := shortCurve (i.open_target.mem_nhds (i.map_source hx)) v
  refine ⟨K.subtype ∘ i.symm ∘ a,?_,fun t => (i.symm (a t)).property,?_,?_⟩
  · rw [Function.comp_apply,Function.comp_apply,h0,i.left_inv hx,map_one]
  · have hsym : ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ i.symm i.target := contMDiffOn_chart_symm
    have ca : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,X) ∞ a := contMDiff_iff_contDiff.mpr hc
    exact hi.comp (fun t => (hsym.contMDiffAt (i.open_target.mem_nhds (ha t))).comp t (ca t))
  · have h : HasFDerivAt (coordMap X G.model K.subtype) (differential X G.model K.subtype)
        (a 0) := by rw [h0]; exact inclusion_deriv G K hi
    exact h.comp_hasDerivAt 0 hd

/-- Extending the unit chart smoothly to the ambient group gives a left
inverse on tangent spaces. It also detects the tangent of every ambient
smooth curve taking values in the subgroup. -/
theorem velocity_range (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype)
    (L : G.carrier → X) (hL : ContMDiffAt 𝓘(ℝ,G.model) 𝓘(ℝ,X) ∞ L 1)
    (he : ∀ k : K, L k.val = chartAt X (1 : K) k) :
    Function.Injective (differential X G.model K.subtype) ∧
      ∀ v, subgroupVelocity G K v → ∃ w : X, differential X G.model K.subtype w = v := by
  let i := chartAt X (1 : K)
  let j := chartAt G.model (1 : G.carrier)
  let x := unitCoord X K
  let y := unitCoord G.model G.carrier
  let F := coordMap X G.model K.subtype
  let R := L ∘ j.symm
  let T := differential X G.model K.subtype
  let U := fderiv ℝ R y
  have hi₁ : (1 : K) ∈ i.source := mem_chart_source X _
  have hj₁ : (1 : G.carrier) ∈ j.source := mem_chart_source G.model _
  have hx : x ∈ i.target := i.map_source hi₁
  have hx' : i.symm x = 1 := i.left_inv hi₁
  have hF : HasFDerivAt F T x := inclusion_deriv G K hi
  have hR : HasFDerivAt R U y := by
    have hm := (contMDiffAt_iff.mp hL).2
    rw [modelWithCornersSelf_coe,Set.range_id,contDiffWithinAt_univ] at hm
    exact (hm.differentiableAt (by simp)).hasFDerivAt
  constructor
  · have hxy : F x = y := by
      change j (K.subtype (i.symm x)) = j 1
      rw [hx',map_one]
    have hlim : ContinuousAt (fun z => K.subtype (i.symm z)) x :=
      continuous_subtype_val.continuousAt.comp (i.continuousAt_symm hx)
    have hne : ∀ᶠ z in 𝓝 x, K.subtype (i.symm z) ∈ j.source :=
      hlim.eventually (j.open_source.eventually_mem (by dsimp only; rw [hx',map_one]; exact hj₁))
    have inv : HasFDerivAt id (U.comp T) x := by
      rw [← hxy] at hR
      apply (hR.comp x hF).congr_of_eventuallyEq
      filter_upwards [hne,i.open_target.mem_nhds hx] with z hz ht
      change z = L (j.symm (j (K.subtype (i.symm z))))
      rw [j.left_inv hz]
      exact ((he (i.symm z)).trans (i.right_inv ht)).symm
    have ider : U.comp T = ContinuousLinearMap.id ℝ X :=
      inv.unique (hasFDerivAt_id (𝕜 := ℝ) x)
    have hl : Function.LeftInverse U T :=
      fun z => congrArg (fun p : X →L[ℝ] X => p z) ider
    exact hl.injective
  · rintro v ⟨c,hc,hmem,hsm,hder⟩
    let b := j ∘ c
    have hb : HasDerivAt b v 0 := hder
    have hb₀ : b 0 = y := by change j (c 0) = j 1; rw [hc]
    have hr₀ : R (b 0) = x := by
      change L (j.symm (j (c 0))) = x
      rw [hc,j.left_inv hj₁]
      exact he 1
    have htr : HasDerivAt (F ∘ R ∘ b) (T (U v)) 0 := by
      rw [← hb₀] at hR
      rw [← hr₀] at hF
      exact hF.comp_hasDerivAt 0 (hR.comp_hasDerivAt 0 hb)
    let k : ℝ → K := fun t => ⟨c t,hmem t⟩
    have hk : Continuous k := hsm.continuous.subtype_mk _
    have hk₀ : k 0 = 1 := Subtype.ext hc
    refine ⟨U v, HasDerivAt.unique (f := b) (htr.congr_of_eventuallyEq ?_) hb⟩
    filter_upwards [(hk.tendsto 0).eventually (i.open_source.eventually_mem (hk₀.symm ▸ hi₁)),
      (hsm.continuous.tendsto 0).eventually (j.open_source.eventually_mem
        (hc.symm ▸ hj₁))] with t ht hu
    change j (c t) = j (K.subtype (i.symm (L (j.symm (j (c t))))))
    rw [j.left_inv hu,show L (c t) = i (k t) from he (k t),i.left_inv ht]
    rfl

theorem split [IsManifold 𝓘(ℝ,X) ∞ K]
    (h514 : reductiveWithCompactRealForm G K)
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype)
    (L : G.carrier → X) (hL : ContMDiffAt 𝓘(ℝ,G.model) 𝓘(ℝ,X) ∞ L 1)
    (he : ∀ k : K, L k.val = chartAt X (1 : K) k) :
    Function.Bijective (fun z : X × X => differential X G.model K.subtype z.1 +
      Complex.I • differential X G.model K.subtype z.2) := by
  obtain ⟨hin,honto⟩ := velocity_range G K hi L hL he
  let T := differential X G.model K.subtype
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ hab
    have eq : (T a,T b) = (T c,T d) :=
      (h514.2.2 (T a + Complex.I • T b)).unique
        ⟨velocity G K hi a, velocity G K hi b, rfl⟩
        ⟨velocity G K hi c, velocity G K hi d, hab⟩
    exact Prod.ext (hin (congrArg Prod.fst eq)) (hin (congrArg Prod.snd eq))
  · intro v
    obtain ⟨⟨a,b⟩,⟨ha,hb,heq⟩,_⟩ := h514.2.2 v
    obtain ⟨a',ea⟩ := honto _ ha
    obtain ⟨b',eb⟩ := honto _ hb
    exact ⟨(a',b'), (congrArg₂ (fun u w => u + Complex.I • w) ea eb).trans heq.symm⟩

end CompactFormComparison

/-- The compact subgroup in Definition 5.15 has a Lie atlas for its
subspace topology. With these charts the direct sum condition on velocities
is exactly the bijectivity required for the homogeneous target. -/
theorem compactForm_of_reductive (G : ComplexManifold.{u}) [NormedSpace ℝ G.model]
    [IsScalarTower ℝ ℂ G.model] [FiniteDimensional ℂ G.model] [Group G.carrier]
    [T2Space G.carrier] [SecondCountableTopology G.carrier] [ConnectedSpace G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] [IsTopologicalGroup G.carrier]
    (K : Subgroup G.carrier) (hG : IsComplexReductive G.model G.carrier)
    (h514 : reductiveWithCompactRealForm G K) :
    ∃ (X : Submodule ℝ G.model) (a : ChartedSpace X K),
      letI := a
      ∃ b : LieGroup 𝓘(ℝ,X) ∞ K,
        letI := b
        ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype ∧
          Function.Bijective (fun z : X × X => differential X G.model K.subtype z.1 +
            Complex.I • differential X G.model K.subtype z.2) := by
  have : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  have : LieGroup 𝓘(ℝ,G.model) ∞ G.carrier := cartanRealLieGroup hG
  have : CompactSpace K := isCompact_iff_compactSpace.mp h514.2.1
  obtain ⟨W,X,⟨A⟩⟩ := CosetDescent.exists_cosetBox (E := G.model) K
  let a := A.subgroupCharts
  have b : LieGroup 𝓘(ℝ,X) ∞ K := A.subgroup_lieGroup
  have hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype := A.smooth_subtype
  let c := A.chart (A.w₀,A.v₀) * ((↑(1 : K) : G.carrier)⁻¹)
  let L : G.carrier → X := fun g => (A.chart.symm (c * g)).2
  have he (k : K) : L k.val = chartAt X (1 : K) k := rfl
  have hp : c * 1 ∈ A.patch := by
    simp only [c,Subgroup.coe_one,inv_one,mul_one]
    exact A.in_patch A.hw₀ A.hv₀
  have hm : ContMDiffAt 𝓘(ℝ,G.model) 𝓘(ℝ,G.model) ∞ (fun g : G.carrier => c * g) 1 :=
    contMDiffAt_const.mul contMDiffAt_id
  have hs : ContMDiff 𝓘(ℝ,W × X) 𝓘(ℝ,X) ∞ (fun p : W × X => p.2) :=
    contMDiff_iff_contDiff.mpr contDiff_snd
  have hL : ContMDiffAt 𝓘(ℝ,G.model) 𝓘(ℝ,X) ∞ L 1 :=
    (hs _).comp 1 ((A.smooth_symm_patch hp).comp 1 hm)
  exact ⟨X,a,b,hi,CompactFormComparison.split G K h514 hi L hL he⟩

end NzLean.NonlinearHarmonicMetrics.Definition515
end
