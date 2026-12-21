import NonlinearBKNMorphism.Algebra.LieAlgebras.ReductiveComplexGroup

noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace IsManifold
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Algebra.LieAlgebras
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000

variable (G : ComplexManifold.{0}) [Group G.carrier]
  [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] [IsTopologicalGroup G.carrier]

/-- The identity component with the inherited group law. -/
def identitySubgroup : Subgroup G.carrier := Subgroup.connectedComponentOfOne G.carrier

omit [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] in
theorem identitySubgroup_val :
    (identitySubgroup G : Set G.carrier) = connectedComponent (1 : G.carrier) := rfl

omit [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] in
theorem identitySubgroup_open : IsOpen (identitySubgroup G : Set G.carrier) := by
  let _ : LocallyConnectedSpace G.carrier := ChartedSpace.locallyConnectedSpace G.model G.carrier
  rw [identitySubgroup_val]
  exact isOpen_connectedComponent

def identityOpen : Opens G.carrier := ⟨identitySubgroup G, identitySubgroup_open G⟩

/-- The identity component carries the original complex charts restricted
to an open subspace, with exactly the same model space. -/
def identityManifold : ComplexManifold.{0} where
  carrier := ↥(identitySubgroup G)
  model := G.model
  countableBasis := inferInstanceAs (SecondCountableTopology ↥(identitySubgroup G : Set G.carrier))
  charted := inferInstanceAs (ChartedSpace G.model (identityOpen G))
  smoothAtlas := inferInstanceAs (IsManifold 𝓘(ℂ,G.model) ⊤ (identityOpen G))

instance identityCharts : ChartedSpace G.model (identityManifold G).carrier :=
  (identityManifold G).charted

instance identitySubgroupCharts : ChartedSpace G.model (identitySubgroup G) :=
  (identityManifold G).charted

instance identityGroup : Group (identityManifold G).carrier :=
  inferInstanceAs (Group (identitySubgroup G))

instance identityConnected : ConnectedSpace (identityManifold G).carrier :=
  isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := (1 : G.carrier)))


instance identityNormal : (identitySubgroup G).Normal where
  conj_mem x hx g := by
    have h : Continuous (fun y : G.carrier => g * y * g⁻¹) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have hh := h.image_connectedComponent_subset (1 : G.carrier)
    rw [mul_one, mul_inv_cancel] at hh
    exact hh ⟨x,hx,rfl⟩

omit [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] in
theorem identityChart_apply (x : (identityManifold G).carrier) :
    chartAt G.model (1 : (identityManifold G).carrier) x =
      chartAt G.model (1 : G.carrier) (Subtype.val x) := rfl

omit [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] in
theorem identityChart_symm {y : G.model}
    (hy : y ∈ (chartAt G.model (1 : (identityManifold G).carrier)).target) :
    Subtype.val ((chartAt G.model (1 : (identityManifold G).carrier)).symm y) =
      (chartAt G.model (1 : G.carrier)).symm y :=
  ((chartAt G.model (1 : G.carrier)).subtypeRestr_symm_eqOn (U := identityOpen G)
    ⟨(1 : (identityManifold G).carrier)⟩ hy).symm

omit [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] in
theorem identity_contMDiff :
    ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ⊤
      (fun x : (identityManifold G).carrier => Subtype.val x) :=
  contMDiff_subtype_val (U := identityOpen G)

omit [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] in
theorem identity_mdifferentiable {f : G.model → (identityManifold G).carrier}
    (hf : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) (Subtype.val ∘ f)) :
    MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) f := by
  intro x
  exact (liftPropWithinAt_subtypeVal_comp_iff (U := identityOpen G)
    (P := DifferentiableWithinAtProp 𝓘(ℂ,G.model) 𝓘(ℂ,G.model)) f univ x).mp (hf x)

omit [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] in
theorem identity_contMDiffAt_of_val {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℂ E H} {f : X → (identityManifold G).carrier} {x : X}
    (hf : ContMDiffAt I 𝓘(ℂ,G.model) ⊤ (Subtype.val ∘ f) x) :
    ContMDiffAt I 𝓘(ℂ,G.model) ⊤ f x :=
  (liftPropWithinAt_subtypeVal_comp_iff (U := identityOpen G)
    (P := ContDiffWithinAtProp I 𝓘(ℂ,G.model) ⊤) f univ x).mp hf

instance identitySmoothAtlas : IsManifold 𝓘(ℂ,G.model) ⊤ (identityManifold G).carrier :=
  (identityManifold G).smoothAtlas

instance identityLie : LieGroup 𝓘(ℂ,G.model) ⊤ (identityManifold G).carrier := by
  have hi := identity_contMDiff G
  let _ : ContMDiffMul 𝓘(ℂ,G.model) ⊤ (identityManifold G).carrier := by
    constructor
    intro p
    exact identity_contMDiffAt_of_val G (((hi.comp contMDiff_fst).mul (hi.comp contMDiff_snd)) p)
  constructor
  intro x
  exact identity_contMDiffAt_of_val G (hi.inv x)

instance identityLie_model : LieGroup 𝓘(ℂ,(identityManifold G).model) ⊤
    (identityManifold G).carrier := identityLie G

instance identityTopology : IsTopologicalGroup (identityManifold G).carrier :=
  inferInstanceAs (IsTopologicalGroup (identitySubgroup G))

/- The local inverses of a covering of the identity group are still
local inverses in the ambient group because the inclusion is open. -/
omit [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] in
theorem identity_cover {S : ComplexManifold.{0}} {r : ℕ}
    {F : (Fin r → ℂ) × S.carrier → (identityManifold G).carrier}
    (h : Reductive.HolomorphicCover (identityManifold G) S r univ F) :
    Reductive.HolomorphicCover G S r (connectedComponent (1 : G.carrier))
      (fun z => Subtype.val (F z)) := by
  classical
  obtain ⟨hr,hf,hi⟩ := h
  refine ⟨?_,(identity_contMDiff G).comp hf,?_⟩
  · ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact (F z).property
    · intro hy
      let t : (identityManifold G).carrier := ⟨y,hy⟩
      obtain ⟨z,hz⟩ : t ∈ Set.range F := by rw [hr]; exact mem_univ _
      exact ⟨z,congrArg (fun v : (identityManifold G).carrier => Subtype.val v) hz⟩
  · intro x
    obtain ⟨b,hb,hl,hr⟩ := hi x
    let B := fun y : G.carrier => if hy : y ∈ identitySubgroup G then b ⟨y,hy⟩ else x
    have he (y : (identityManifold G).carrier) : B (Subtype.val y) = b y := by
      unfold B
      rw [dite_eq_left y.property]
      exact congrArg b (Subtype.ext rfl)
    refine ⟨B,?_,?_,?_⟩
    · apply (contMDiffAt_subtype_iff (U := identityOpen G) (f := B) (x := F x)).mp
      exact hb.congr_of_eventuallyEq (Eventually.of_forall he)
    · exact hl.mono fun z hz => (he (F z)).trans hz
    · have hh := (identitySubgroup_open G).isOpenEmbedding_subtypeVal.map_nhds_eq (F x)
      rw [← hh, eventually_map]
      filter_upwards [hr] with y hy
      exact congrArg (fun t : (identityManifold G).carrier => Subtype.val t)
        ((congrArg F (he y)).trans hy)

/-- The finite central kernel is unchanged on composing the torus
presentation with the inclusion of the identity subgroup. -/
theorem torus_identity (h : IsReductiveComplexGroup (identityManifold G)) :
    Reductive.TorusPresentation G (connectedComponent (1 : G.carrier)) := by
  obtain ⟨r,S,gS,lS,cS,ss,q,hf,hc,hq⟩ :=
    (isReductiveComplexGroup_iff_torus_of_connected (identityManifold G)).mp h
  let ι : (identityManifold G).carrier →* G.carrier := (identitySubgroup G).subtype
  have hker := MonoidHom.ker_comp_of_injective q ι (identitySubgroup G).subtype_injective
  refine ⟨r,S,gS,lS,cS,ss,ι.comp q,?_,?_,identity_cover G hq⟩
  · rw [hker]
    exact hf
  · rw [hker]
    exact hc

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
