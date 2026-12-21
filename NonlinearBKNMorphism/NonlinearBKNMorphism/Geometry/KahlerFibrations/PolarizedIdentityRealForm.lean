import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedGroupReductivity
import NonlinearBKNMorphism.Geometry.Mabuchi.RealFormFromGeodesicity
import NonlinearBKNMorphism.Algebra.LieTheory.CartanCosetSeparation
import Batteries.Tactic.OpenPrivate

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

open ComplexFiberBundle.Algebra.LieGroups.CentralCover
open ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
open NzLean.NonlinearHarmonicMetrics.CartanCosetSeparation

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open private sameLine chain modelSlope from NonlinearBKNMorphism.Algebra.LieTheory.CartanCosetSeparation
open private componentChart firstOrder_component closedIntersection from
  NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedGroupReductivity

variable {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]

section Group
variable [IsTopologicalGroup G.carrier]

/-- Identification with the Lie algebra expressed using holomorphic
one-parameter groups in the definition of a compact real form. -/
theorem lie_eq_subgroupLie (c : ExpChart G.carrier G.model)
    (K : Subgroup G.carrier) (hK : IsCompact (K : Set G.carrier))
    (hd : ∀ X, chartD G.model G.model c.exp 0 X = X)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp)
    (ha : ∀ (X : G.model) (s t : ℂ), c.exp ((s+t) • X) = c.exp (s • X) * c.exp (t • X)) :
    (compactLie c K hK : Set G.model) = subgroupLie G.model G.carrier K := by
  ext X
  let a : ℂ →+ Additive G.carrier :=
    { toFun t := Additive.ofMul (c.exp (t • X))
      map_zero' := congrArg Additive.ofMul (by rw [zero_smul,c.exp_zero])
      map_add' s t := congrArg Additive.ofMul (ha X s t) }
  let d : ℂ →L[ℂ] G.model := (1 : ℂ →L[ℂ] ℂ).smulRight X
  have hgen : Generates G.model G.carrier X a := by
    have dm : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,G.model) d :=
      fun t => mdifferentiableAt_iff_differentiableAt.mpr (d.differentiableAt)
    refine ⟨hol.comp dm,?_⟩
    change chartD ℂ G.model (c.exp ∘ d) 0 1 = X
    rw [chain 0 (dm 0) (hol _),modelSlope,d.fderiv,map_zero,hd]
    exact one_smul ℂ X
  have he (t : ℝ) : evalLine a (t : ℂ) = c.exp (t • X) := by
    change c.exp ((t : ℂ) • X) = c.exp (t • X)
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) t]
    rfl
  constructor
  · intro h
    refine ⟨a,hgen,fun t => ?_⟩
    rw [he]
    exact h t
  · rintro ⟨b,hb,h⟩ t
    have hm : HolMul G.model G.carrier :=
      (contMDiff_mul 𝓘(ℂ,G.model) ⊤).mdifferentiable (by simp)
    rw [← he,sameLine hm hgen hb]
    exact h t

/-- The actual subgroup, with its subspace topology, is the connected
compact real form and gives the universal complexification map. -/
def IsConnectedCompactForm (G : ComplexManifold.{0}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] (K : Subgroup G.carrier) : Prop :=
  IsReductiveComplexGroup G ∧ IsMaximalCompact K ∧ CompactRealForm G.model K ∧
  ConnectedSpace K ∧ ∃ (D : Submodule ℝ G.model) (_ : ChartedSpace D K)
    (_ : LieGroup 𝓘(ℝ,D) ∞ K), (D : Set G.model) = subgroupLie G.model G.carrier K ∧
    ComplexificationMap D K G K.subtype

theorem connectedCompactForm [ConnectedSpace G.carrier]
    (c : ExpChart G.carrier G.model) (K : Subgroup G.carrier) (hK : IsCompact (K : Set G.carrier))
    (hd : ∀ X, chartD G.model G.model c.exp 0 X = X)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp)
    (di : ∀ᶠ y in 𝓝 (1 : G.carrier), MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp.symm y)
    (ha : ∀ (X : G.model) (s t : ℂ), c.exp ((s+t) • X) = c.exp (s • X) * c.exp (t • X))
    (span : compactLie c K hK ⊔ imaginary (compactLie c K hK) = ⊤)
    (hB : imaginaryBound c K) : IsConnectedCompactForm G K := by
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
  have hD := lie_eq_subgroupLie (G := G) c K hK hd hol ha
  have hmax := compactCartanMaximal c K hK hm hol di span hB
    (fun g => ⟨1,by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _⟩)
  obtain ⟨a,b,hi,hdi⟩ := polarizedRealSubgroup (G := G) c K hK hd hol di hlog
  obtain ⟨r,_,hr,hrK,_⟩ := polarizedCartanRetraction (G := G) c K hK hC
  have hconn : ConnectedSpace K :=
    Function.Surjective.connectedSpace (show Function.Surjective r from fun k => ⟨k,hrK k⟩) hr
  exact ⟨reductive_of_proper_imaginary (G := G) c K hK hd hol di span hB,hmax,
    ⟨hK,_,hD,hc.disjoint,span⟩,hconn,_,a,b,hD,polarizedCartanExtension
      (G := G) c K hK hC hc hi hdi⟩

/-- Pull back the stabilizer to the identity subgroup without changing
the underlying elements or topology. -/
def identityIntersection (G : ComplexManifold.{0}) [Group G.carrier] [IsTopologicalGroup G.carrier]
    (K : Subgroup G.carrier) : Subgroup (identityManifold G).carrier :=
  K.comap (identitySubgroup G).subtype

theorem compactFormOnIdentity
    (c : ExpChart G.carrier G.model) (K : Subgroup G.carrier) (hK : IsCompact (K : Set G.carrier))
    (hd : ∀ X, chartD G.model G.model c.exp 0 X = X)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp)
    (di : ∀ᶠ y in 𝓝 (1 : G.carrier), MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp.symm y)
    (ha : ∀ (X : G.model) (s t : ℂ), c.exp ((s+t) • X) = c.exp (s • X) * c.exp (t • X))
    (span : compactLie c K hK ⊔ imaginary (compactLie c K hK) = ⊤)
    (hB : imaginaryBound c K) :
    IsConnectedCompactForm (identityManifold G) (identityIntersection G K) := by
  let N := identitySubgroup G
  let K₀ := identityIntersection G K
  let q := componentChart G c hol
  have hK₀ : IsCompact (K₀ : Set (identityManifold G).carrier) := closedIntersection (G := G) K hK
  have hq : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) q.exp :=
    identity_mdifferentiable G hol
  apply connectedCompactForm (G := identityManifold G) q K₀ hK₀
    (firstOrder_component c hd hol hq) hq
  · have ht : Tendsto (fun g : ↥N => g.val) (𝓝 1) (𝓝 (1 : G.carrier)) :=
      continuous_subtype_val.tendsto _
    filter_upwards [ht.eventually di] with y hy
    exact hy.comp y ((identity_contMDiff G y).mdifferentiableAt (by simp))
  · intro X s t
    exact Subtype.ext (ha X s t)
  · have he : compactLie q K₀ hK₀ = compactLie c K hK := by
      ext x
      rfl
    exact (congrArg (fun D : Submodule ℝ G.model => D ⊔ imaginary D) he).trans span
  · intro B h
    obtain ⟨M,hM⟩ := hB _ (h.image continuous_subtype_val)
    exact ⟨M,fun X hx he => hM X hx ⟨_,he,rfl⟩⟩

omit [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] in
theorem component_eq_intersection (K : Subgroup G.carrier)
    (h : ConnectedSpace (identityIntersection G K)) (k : K) :
    k ∈ connectedComponent (1 : K) ↔ (k : G.carrier) ∈ connectedComponent (1 : G.carrier) := by
  constructor
  · intro hk
    exact continuous_subtype_val.image_connectedComponent_subset (1 : K) ⟨k,hk,rfl⟩
  · intro hk
    let f : identityIntersection G K → K := fun x => ⟨Subtype.val x.val,x.property⟩
    have hf : Continuous f :=
      ((show Continuous (fun x : (identityManifold G).carrier => Subtype.val x)
        from continuous_subtype_val).comp
        (show Continuous (fun x : identityIntersection G K => x.val)
        from continuous_subtype_val)).subtype_mk _
    have hr : (1 : K) ∈ range f := ⟨1,rfl⟩
    exact (isPreconnected_range hf).subset_connectedComponent hr
      ⟨⟨⟨(k : G.carrier),hk⟩,k.property⟩,rfl⟩

end Group

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}

/- The concrete orbit equality needed to reach all components can
be tested on pullbacks, without choosing lifts to a path space. -/
omit [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] in
theorem meets_components_iff_orbit (A : PolarizedAction L (complexFrame G)) (u : Forms n Y) :
    (∀ g : G.carrier, ∃ k : polarizedStabilizer A u, g ∈ connectedComponent (k : G.carrier)) ↔
    range (fun g : G.carrier => pull (A.act g) u) =
      (fun g : G.carrier => pull (A.act g) u) '' connectedComponent (1 : G.carrier) := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  have hmul (g h : G.carrier) : pull (A.act (g*h)) u = pull (A.act h) (pull (A.act g) u) := by
    rw [show A.act (g*h) = A.act g * A.act h from bihol_ext (A.mul g h),pull_mul]
  constructor
  · intro h
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨g,rfl⟩
    obtain ⟨k,hk⟩ := h g
    refine ⟨(k : G.carrier)⁻¹ * g,?_,?_⟩
    · have t : Continuous (fun x => (k : G.carrier)⁻¹ * x) := continuous_const.mul continuous_id
      have p := t.image_connectedComponent_subset (k : G.carrier)
      rw [inv_mul_cancel] at p
      exact p ⟨g,hk,rfl⟩
    · have hv : pull (A.act (k : G.carrier)⁻¹) u = u := (polarizedStabilizer A u).inv_mem k.property
      exact (hmul _ _).trans (congrArg (pull (A.act g)) hv)
  · intro h g
    have hg : pull (A.act g) u ∈ (fun a : G.carrier => pull (A.act a) u) ''
        connectedComponent (1 : G.carrier) := h ▸ mem_range_self g
    obtain ⟨a,ha,he⟩ := hg
    have hv : g * a⁻¹ ∈ polarizedStabilizer A u := by
      change pull (A.act (g * a⁻¹)) u = u
      rw [hmul,← he,← hmul,mul_inv_cancel,show A.act 1 = 1 from bihol_ext A.one,pull_one]
    refine ⟨⟨g * a⁻¹,hv⟩,?_⟩
    have t : Continuous (fun x => (g * a⁻¹) * x) := continuous_const.mul continuous_id
    have p := t.image_connectedComponent_subset (1 : G.carrier)
    rw [mul_one] at p
    exact p ⟨a,ha,inv_mul_cancel_right g a⟩

/-- The connected isometry group is precisely the stabilizer in the
identity component. It is a compact real form of that complex Lie group.
An equality of pullback orbits suffices for the assertions on the full group. -/
theorem polarizedIdentityRealForm
    (A : PolarizedAction L (complexFrame G)) (ho : Kahler om) (hL : InChernClass L om)
    (hc : ∃ r : ℝ, ∀ p : Patch n Y, ∀ x ∈ p.dom, CscK.scalar (om p) x = r) :
    letI : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
    let K := polarizedStabilizer A om
    IsConnectedCompactForm (identityManifold G) (identityIntersection G K) ∧
    (∀ k : K, k ∈ connectedComponent (1 : K) ↔
      (k : G.carrier) ∈ connectedComponent (1 : G.carrier)) ∧
    (range (fun g : G.carrier => pull (A.act g) om) =
      (fun g : G.carrier => pull (A.act g) om) '' connectedComponent (1 : G.carrier) →
      IsReductiveComplexGroup G ∧ IsMaximalCompact K) := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  obtain ⟨c,hd,hol,di,ha⟩ := generalExponentialChart G.model G.carrier
  have h := compactFormOnIdentity (G := G) c _ (compactInLieGroup A ho hL) hd hol di ha
    (stabilizerSpans A ho hL hc c hd hol) (polarizedImaginaryBound A ho hL c hd hol ha)
  exact ⟨h,component_eq_intersection (G := G) _ h.2.2.2.1,
    fun he => (polarizedGroupReductivity A ho hL hc).2.2
      ((meets_components_iff_orbit A om).mpr he)⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
