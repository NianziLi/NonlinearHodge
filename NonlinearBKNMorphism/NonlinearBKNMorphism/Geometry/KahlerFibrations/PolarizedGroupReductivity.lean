import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedCartanTopology
import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedRealSubgroup
import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedCartanComplexification

import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedIdentityGroup

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieAlgebras
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]

section Connected
variable [ConnectedSpace G.carrier] [IsTopologicalGroup G.carrier]

/-- A compact real form with proper imaginary exponential gives universal
complexification, hence the torus and semisimple presentation. -/
theorem reductive_of_proper_imaginary
    (c : ExpChart G.carrier G.model) (K : Subgroup G.carrier) (hK : IsCompact (K : Set G.carrier))
    (hd : ∀ X, chartD G.model G.model c.exp 0 X = X)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp)
    (di : ∀ᶠ y in 𝓝 (1 : G.carrier), MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp.symm y)
    (span : compactLie c K hK ⊔ imaginary (compactLie c K hK) = ⊤)
    (hB : imaginaryBound c K) :
    IsReductiveComplexGroup G := by
  let : LocallyCompactSpace G.carrier := ChartedSpace.locallyCompactSpace G.model G.carrier
  have hc : IsCompl (compactLie c K hK) (imaginary (compactLie c K hK)) := by
    refine ⟨Submodule.disjoint_def.mpr ?_,codisjoint_iff.mpr span⟩
    rintro _ hZ ⟨W,hW,rfl⟩
    have hg : c.exp (Complex.I • W) ∈ K := by
      change ∀ t : ℝ, c.exp (t • (Complex.I • W)) ∈ K at hZ
      simpa only [one_smul] using hZ 1
    have hw := imaginaryZero c K hB K hK W hW hg
    change Complex.I • W = 0
    rw [hw,smul_zero]
  have hm := (contMDiff_mul 𝓘(ℂ,G.model) ⊤ (G := G.carrier)).mdifferentiable (by simp)
  have hC := compactCartanHomeomorphism c K hK hm hol di hc hB
  have hlog := compactLog c K hK hm hol di hc hB
  obtain ⟨a,b,hi,hdi⟩ := polarizedRealSubgroup (G := G) c K hK hd hol di hlog
  apply (isReductiveComplexGroup_iff_complexification_of_connected G).mpr
  exact polarizedCartanComplexification (G := G) c K hK hC hc hi hdi

end Connected

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}

/-- In the connected case both group-theoretic conclusions follow from the
polarized cscK geometry and the holomorphic group action. -/
theorem connectedPolarizedReductive [ConnectedSpace G.carrier]
    (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om)
    (hc : ∃ r : ℝ, ∀ p : Patch n Y, ∀ x ∈ p.dom, CscK.scalar (om p) x = r) :
    IsReductiveComplexGroup G ∧ IsMaximalCompact (polarizedStabilizer A om) := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  obtain ⟨c,hd,hol,di,ha⟩ := generalExponentialChart G.model G.carrier
  exact ⟨reductive_of_proper_imaginary (G := G) c (polarizedStabilizer A om)
    (compactInLieGroup A ho hL) hd hol di (stabilizerSpans A ho hL hc c hd hol)
    (polarizedImaginaryBound A ho hL c hd hol ha),maximalCompactConnected A ho hL hc⟩

section Identity
variable [IsTopologicalGroup G.carrier]

omit [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] in
private lemma exp_component (c : ExpChart G.carrier G.model)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp) (x : G.model) :
    c.exp x ∈ identitySubgroup G := by
  change c.exp x ∈ connectedComponent (1 : G.carrier)
  have h := isPreconnected_range hol.continuous
  exact h.subset_connectedComponent ⟨0,c.exp_zero⟩ (mem_range_self x)

/-- Restrict the exponential to the identity component in exactly the same
coordinates. All real-time and imaginary-time exponentials are unchanged. -/
private def componentChart (G : ComplexManifold.{0}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] [IsTopologicalGroup G.carrier]
    (c : ExpChart G.carrier G.model)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp) :
    ExpChart (identityManifold G).carrier G.model := by
  let p : OpenPartialHomeomorph G.model ↥(identitySubgroup G) :=
    { toFun x := ⟨c.exp x,exp_component (G := G) c hol x⟩
      invFun g := c.exp.symm g.val
      source := c.exp.source
      target := Subtype.val ⁻¹' c.exp.target
      map_source' := fun _ hx => c.exp.map_source hx
      map_target' := fun _ hx => c.exp.map_target hx
      left_inv' := fun _ hx => c.exp.left_inv hx
      right_inv' := fun _ hx => Subtype.ext (c.exp.right_inv hx)
      open_source := c.exp.open_source
      open_target := c.exp.open_target.preimage continuous_subtype_val
      continuousOn_toFun := (hol.continuous.subtype_mk _).continuousOn
      continuousOn_invFun := c.exp.symm.continuousOn.comp
        continuous_subtype_val.continuousOn (fun _ h => h) }
  exact ⟨p,c.zero_mem,Subtype.ext c.exp_zero,
    fun X s t => Subtype.ext (c.exp_add X s t),fun g => c.mul_chart ((identitySubgroup G).subtype g)⟩

private lemma firstOrder_component
    (c : ExpChart G.carrier G.model)
    (hd : ∀ X, chartD G.model G.model c.exp 0 X = X)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp)
    (hol' : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) (componentChart G c hol).exp) :
    ∀ X, chartD G.model G.model (componentChart G c hol).exp 0 X = X := by
  let q := componentChart G c hol
  have eq : chartAt G.model (q.exp 0) ∘ q.exp =
      chartAt G.model (c.exp 0) ∘ c.exp := by
    rw [q.exp_zero,c.exp_zero]
    funext x
    exact identityChart_apply G (q.exp x)
  intro X
  have h := hd X
  rw [chartD,mfderiv,ite_eq_left (hol 0)] at h
  rw [chartD,mfderiv,ite_eq_left (hol' 0)]
  change fderivWithin ℂ ((chartAt G.model (q.exp 0) ∘ q.exp) ∘
    (chartAt G.model (0 : G.model)).symm) (range (id : G.model → G.model))
    (chartAt G.model (0 : G.model) 0) X = X
  rw [eq]
  exact h

omit [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] in
private lemma closedIntersection (K : Subgroup G.carrier) (hK : IsCompact (K : Set G.carrier)) :
    IsCompact (K.comap (identitySubgroup G).subtype : Set ↥(identitySubgroup G)) := by
  let N := identitySubgroup G
  apply Topology.IsInducing.isCompact_iff (f := (Subtype.val : N → G.carrier)) ⟨rfl⟩ |>.mpr
  have eq : Subtype.val '' (K.comap N.subtype : Set ↥N) = (K : Set G.carrier) ∩ N := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,y.property⟩
    · rintro ⟨hx,hx'⟩
      exact ⟨⟨x,hx'⟩,hx,rfl⟩
  rw [eq]
  exact hK.inter_right isClosed_connectedComponent

/-- Restriction of proper exponential coordinates to the identity component
keeps the same tangent subspace, including for disconnected G. -/
theorem identity_of_proper_imaginary
    (c : ExpChart G.carrier G.model) (K : Subgroup G.carrier) (hK : IsCompact (K : Set G.carrier))
    (hd : ∀ X, chartD G.model G.model c.exp 0 X = X)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp)
    (di : ∀ᶠ y in 𝓝 (1 : G.carrier), MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp.symm y)
    (span : compactLie c K hK ⊔ imaginary (compactLie c K hK) = ⊤)
    (hB : imaginaryBound c K) :
    Reductive.TorusPresentation G (connectedComponent (1 : G.carrier)) := by
  let N := identitySubgroup G
  let K₀ : Subgroup ↥N := K.comap N.subtype
  let q := componentChart G c hol
  have hK₀ : IsCompact (K₀ : Set ↥N) := closedIntersection (G := G) K hK
  let _ : IsTopologicalGroup (identityManifold G).carrier :=
    topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  have hq : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) q.exp :=
    identity_mdifferentiable G hol
  apply torus_identity G
  apply reductive_of_proper_imaginary (G := identityManifold G) q K₀ hK₀
    (firstOrder_component c hd hol hq) hq
  · have ht : Tendsto (fun g : ↥N => g.val) (𝓝 1) (𝓝 (1 : G.carrier)) :=
      continuous_subtype_val.tendsto _
    filter_upwards [ht.eventually di] with y hy
    exact hy.comp y ((identity_contMDiff G y).mdifferentiableAt (by simp))
  · have he : compactLie q K₀ hK₀ = compactLie c K hK := by
      ext x
      rfl
    exact (congrArg (fun D : Submodule ℝ G.model => D ⊔ imaginary D) he).trans span
  · intro B h
    obtain ⟨M,hM⟩ := hB _ (h.image continuous_subtype_val)
    exact ⟨M,fun X hx he => hM X hx ⟨_,he,rfl⟩⟩

omit [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] in
theorem finiteComponents_of_meeting
    (K : Subgroup G.carrier) (hK : IsCompact (K : Set G.carrier))
    (hall : ∀ g : G.carrier, ∃ k : K, g ∈ connectedComponent (k : G.carrier)) :
    Reductive.FiniteComponentGroup G := by
  let N := identitySubgroup G
  let : DiscreteTopology (G.carrier ⧸ N) := QuotientGroup.discreteTopology_iff.mpr
    (identitySubgroup_open G)
  let p : G.carrier → G.carrier ⧸ N := QuotientGroup.mk
  have hp : Continuous p := QuotientGroup.continuous_mk
  have hr : p '' (K : Set G.carrier) = univ := by
    refine eq_univ_of_forall ?_
    intro u
    refine Quotient.inductionOn u ?_
    intro g
    obtain ⟨k,hk⟩ := hall g
    have h : p g ∈ p '' connectedComponent (k : G.carrier) := mem_image_of_mem _ hk
    rw [hp.image_connectedComponent_eq_singleton] at h
    exact ⟨k,k.property,(Set.mem_singleton_iff.mp h).symm⟩
  have hf := (hK.image hp).finite_of_discrete
  rw [hr] at hf
  exact ⟨N,identitySubgroup_val G,inferInstance,Finite.of_finite_univ hf⟩

end Identity

/-- The identity component always has a finite central presentation. Thus the
remaining obstruction to reductivity is exactly finiteness of the component
group. If each component meets the actual metric stabilizer, its compactness
supplies finiteness as well as maximal compactness. -/
theorem polarizedGroupReductivity
    (A : PolarizedAction L (complexFrame G)) (ho : Kahler om) (hL : InChernClass L om)
    (hc : ∃ r : ℝ, ∀ p : Patch n Y, ∀ x ∈ p.dom, CscK.scalar (om p) x = r) :
    Reductive.TorusPresentation G (connectedComponent (1 : G.carrier)) ∧
    (IsReductiveComplexGroup G ↔ Reductive.FiniteComponentGroup G) ∧
    ((∀ g : G.carrier, ∃ k : polarizedStabilizer A om, g ∈ connectedComponent (k : G.carrier)) →
      IsReductiveComplexGroup G ∧ IsMaximalCompact (polarizedStabilizer A om)) := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  obtain ⟨c,hd,hol,di,ha⟩ := generalExponentialChart G.model G.carrier
  have hK := compactInLieGroup A ho hL
  have ht := identity_of_proper_imaginary (G := G) c _ hK hd hol di
    (stabilizerSpans A ho hL hc c hd hol) (polarizedImaginaryBound A ho hL c hd hol ha)
  refine ⟨ht,⟨fun h => h.2,fun h => ⟨ht,h⟩⟩,fun hall => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,hm⟩ := maximalOnStabilizerComponents A ho hL hc
  exact ⟨⟨ht,finiteComponents_of_meeting (G := G) _ hK hall⟩,hm hall⟩


end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
