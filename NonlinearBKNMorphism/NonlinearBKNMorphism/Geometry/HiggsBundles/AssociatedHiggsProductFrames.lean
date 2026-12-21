import NonlinearBKNMorphism.Geometry.HiggsBundles.AssociatedHiggsGluing
import NonlinearBKNMorphism.Algebra.LieTheory.OrbitManifoldBracket

/-! # Associated Higgs fields from holomorphic product frames -/

noncomputable section
open Set Filter Bundle VectorField
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.AssociatedHiggs

universe u
variable {S X G Y : ComplexManifold.{u}} [Group G.carrier] [MulAction G.carrier Y.carrier]
local notation "J(" X ")" => 𝓘(ℂ, ComplexManifold.model X)
local notation "IProd" => ModelWithCorners.prod J(S) J(Y)
local notation "IAct" => ModelWithCorners.prod J(G) J(Y)
local notation "IMul" => ModelWithCorners.prod J(G) J(G)

/-- The tangent-model bracket supplied by the Lie group at its identity. -/
def groupTangentBracket (G : ComplexManifold.{u}) [Group G.carrier] : Bracket G.model G.model :=
  inferInstanceAs (Bracket (GroupLieAlgebra J(G) G.carrier) (GroupLieAlgebra J(G) G.carrier))

attribute [local instance] groupTangentBracket

section FrameChange

/-- A change of principal frame is conjugation expressed in the chosen
local coordinates of the group. -/
def conjugationInChart (h : G.carrier) (v : G.model) : G.model :=
  encode G 1 (MulAut.conj h (decode G 1 v))

@[simp] theorem conjugationInChart_zero (h : G.carrier) :
    conjugationInChart h 0 = (0 : G.model) := by
  simp [conjugationInChart]

variable [LieGroup J(G) ⊤ G.carrier]

private theorem conjugation_holomorphic (h : G.carrier) :
    MDifferentiable J(G) J(G) (fun g => MulAut.conj h g) := by
  change MDifferentiable J(G) J(G) (fun g => h * g * h⁻¹)
  exact ((contMDiff_mul_right (I := J(G)) (a := h⁻¹) (n := ⊤)).comp
    (contMDiff_mul_left (I := J(G)) (a := h) (n := ⊤))).mdifferentiable (by simp)

/-- At the identity the differential of coordinate conjugation is the
intrinsic differential of group conjugation. -/
theorem conjugationInChart_derivative (h : G.carrier) :
    HasFDerivAt (conjugationInChart h)
      (mfderiv J(G) J(G) (fun g => MulAut.conj h g) 1) 0 := by
  let c := fun g : G.carrier => MulAut.conj h g
  have dc := (conjugation_holomorphic h (1 : G.carrier)).hasMFDerivAt
  have ce : c 1 = 1 := map_one _
  have en : HasMFDerivAt J(G) J(G) (encode G 1) (c 1) (ContinuousLinearMap.id ℂ G.model) := by
    rw [ce]
    exact encode_derivative_center G 1
  have H : HasMFDerivAt J(G) J(G) (encode G 1 ∘ c) (decode G 1 0) (mfderiv J(G) J(G) c 1) := by
    rw [decode_zero]
    exact en.comp (1 : G.carrier) dc
  have hc := hasMFDerivAt_iff_hasFDerivAt.mp (H.comp 0 (decode_derivative_zero G 1))
  exact hc

/-- If two fiber frames agree after the transition action, their orbit
germs agree after coordinate conjugation. -/
theorem orbit_change_of_fiber_frames
    (actHol : MDifferentiable IAct J(Y) (fun p : G.carrier × Y.carrier => p.1 • p.2))
    (h : G.carrier) (y : Y.carrier) (f g : Y.carrier → X.carrier)
    (frames : f =ᶠ[𝓝 y] fun z => g (h • z)) :
    (fun v : G.model => f (decode G 1 v • y)) =ᶠ[𝓝 0]
      (fun v : G.model => g (decode G 1 v • (h • y))) ∘ conjugationInChart h := by
  have hd := (decode_hol G (zero_mem_centeredTarget G (1 : G.carrier))).continuousAt
  have ht : Tendsto (fun v : G.model => decode G 1 v • y) (𝓝 0) (𝓝 y) := by
    have H : ContinuousAt (fun v : G.model => decode G 1 v • y) 0 :=
      (actHol _).continuousAt.comp (hd.prodMk continuous_const.continuousAt)
    simpa only [ContinuousAt,decode_zero,one_smul] using H
  have hc : ContinuousAt (fun v : G.model => MulAut.conj h (decode G 1 v)) 0 :=
    (conjugation_holomorphic h _).continuousAt.comp hd
  have hsrc : MulAut.conj h (decode G 1 0) ∈ (chartAt G.model (1 : G.carrier)).source := by
    simpa only [decode_zero,map_one] using mem_chart_source G.model (1 : G.carrier)
  filter_upwards [frames.comp_tendsto ht,
    hc.eventually_mem ((chartAt G.model _).open_source.mem_nhds hsrc)] with v hv hv'
  change f (decode G 1 v • y) = g (h • (decode G 1 v • y)) at hv
  change f (decode G 1 v • y) = g (decode G 1 (conjugationInChart h v) • (h • y))
  rw [hv,conjugationInChart,decode_encode G hv']
  simp [MulAut.conj_apply,mul_smul]

end FrameChange

variable (P : OrbitAtlas S X G.model)

/-- A local biholomorphism represents the orbit by an honest action on the
fiber. Compatibility with the base projection and with the orbit are
identities of the original maps. -/
structure ProductFrameAt (j : P.Index) (x : X.carrier) where
  chart : OpenPartialHomeomorph (S.carrier × Y.carrier) X.carrier
  point : S.carrier × Y.carrier
  point_mem : point ∈ chart.source
  value : chart point = x
  member : MapsTo chart chart.source (P.patch j)
  forwardHol : ContMDiffOn IProd J(X) ⊤ chart chart.source
  inverseHol : ContMDiffOn J(X) IProd ⊤ chart.symm chart.target
  over (p) (hp : p ∈ chart.source) : P.projection (chart p) = p.1
  orbit (p) (hp : p ∈ chart.source) :
    (fun q : G.model × (S.carrier × Y.carrier) => P.orbit j (chart q.2) q.1) =ᶠ[𝓝 (0,p)]
      fun q => chart (q.2.1, decode G 1 q.1 • q.2.2)

variable {P}

private theorem ProductFrameAt.invertible {j : P.Index} {x}
    (F : ProductFrameAt (Y := Y) P j x) {p} (hp : p ∈ F.chart.source) :
    (mfderiv IProd J(X) F.chart p).IsInvertible := by
  have hp' := F.chart.map_source hp
  have h₁ : (F.chart.symm : X.carrier → S.carrier × Y.carrier) ∘
      (F.chart : S.carrier × Y.carrier → X.carrier) =ᶠ[𝓝 p] id := by
    filter_upwards [F.chart.open_source.mem_nhds hp] with q hq
    exact F.chart.left_inv hq
  have h₂ : (F.chart : S.carrier × Y.carrier → X.carrier) ∘
      (F.chart.symm : X.carrier → S.carrier × Y.carrier) =ᶠ[𝓝 (F.chart p)] id := by
    filter_upwards [F.chart.open_target.mem_nhds hp'] with q hq
    exact F.chart.right_inv hq
  have hf := ((F.forwardHol _ hp).contMDiffAt (F.chart.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hg := ((F.inverseHol _ hp').contMDiffAt (F.chart.open_target.mem_nhds hp')).mdifferentiableAt (by simp)
  have l := h₁.mfderiv_eq (I := IProd) (I' := IProd)
  have r := h₂.mfderiv_eq (I := J(X)) (I' := J(X))
  rw [mfderiv_comp p hg hf,mfderiv_id] at l
  have hf' : MDifferentiableAt IProd J(X) F.chart (F.chart.symm (F.chart p)) := by
    rwa [F.chart.left_inv hp]
  rw [mfderiv_comp (F.chart p) hf' hg,F.chart.left_inv hp,mfderiv_id] at r
  exact ContinuousLinearMap.IsInvertible.of_inverse r l

private theorem ProductFrameAt.coefficientAt {j : P.Index} {x}
    (F : ProductFrameAt (Y := Y) P j x) (O : Set S.carrier) (hO : IsOpen O)
    (hx : P.projection x ∈ O) (a : S.carrier → G.model)
    (ha : MDifferentiableOn J(S) J(G) a (O ∩ P.projection '' P.patch j)) :
    MDifferentiableAt J(S) J(G) a F.point.1 := by
  let U := O ∩ (fun s => (s,F.point.2)) ⁻¹' F.chart.source
  have hopen : IsOpen U := hO.inter (F.chart.open_source.preimage
    (continuous_id.prodMk continuous_const))
  have heq : F.point.1 = P.projection x :=
    (F.over _ F.point_mem).symm.trans (congrArg P.projection F.value)
  have hp : F.point.1 ∈ U := ⟨heq.symm ▸ hx,F.point_mem⟩
  apply (ha _ (show F.point.1 ∈ O ∩ P.projection '' P.patch j from
    ⟨hp.1,F.chart F.point,F.member F.point_mem,F.over _ F.point_mem⟩)).mdifferentiableAt
  apply mem_of_superset (hopen.mem_nhds hp)
  intro s hs
  exact ⟨hs.1,F.chart (s,F.point.2),F.member hs.2,F.over _ hs.2⟩

private theorem ProductFrameAt.pullback_orbit {j : P.Index} {x}
    (F : ProductFrameAt (Y := Y) P j x)
    (actHol : MDifferentiable IAct J(Y) (fun p : G.carrier × Y.carrier => p.1 • p.2))
    (a : S.carrier → G.model) :
    mpullback IProd J(X) F.chart (fun z => mfderiv J(G) J(X) (P.orbit j z) 0 (a (P.projection z))) =ᶠ[𝓝 F.point] orbitVertical (Y := Y) a := by
  filter_upwards [F.chart.open_source.mem_nhds F.point_mem] with p hp
  let g (v : G.model) := (p.1, decode G 1 v • p.2)
  let k (t : G.carrier) := t • p.2
  have hk : MDifferentiableAt J(G) J(Y) k 1 :=
    (actHol (1,p.2)).comp 1 (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hv : HasMFDerivAt J(G) J(Y) k (decode G 1 0) (mfderiv J(G) J(Y) k 1) := by
    rw [decode_zero]
    exact hk.hasMFDerivAt
  have hkg : HasMFDerivAt J(G) J(Y) (k ∘ decode G 1) 0 (mfderiv J(G) J(Y) k 1) := by
    have h := hv.comp 0 (decode_derivative_zero G 1)
    change HasMFDerivAt J(G) J(Y) (k ∘ decode G 1) 0
      ((mfderiv J(G) J(Y) k 1).comp (ContinuousLinearMap.id ℂ G.model)) at h
    exact h
  have hg : MDifferentiableAt J(G) IProd g 0 := mdifferentiableAt_const.prodMk hkg.mdifferentiableAt
  have g0 : g 0 = p := by simp [g]
  have hf : MDifferentiableAt IProd J(X) F.chart (g 0) := by
    rw [g0]
    exact ((F.forwardHol _ hp).contMDiffAt (F.chart.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have rel : P.orbit j (F.chart p) =ᶠ[𝓝 (0 : G.model)]
      fun v => F.chart (p.1, decode G 1 v • p.2) :=
    (F.orbit p hp).comp_tendsto ((continuous_id.prodMk continuous_const).continuousAt (x := (0 : G.model)))
  have h := rel.mfderiv_eq (I := J(G)) (I' := J(X))
  change mfderiv J(G) J(X) (P.orbit j (F.chart p)) 0 =
    mfderiv J(G) J(X) ((F.chart : S.carrier × Y.carrier → X.carrier) ∘ g) 0 at h
  erw [mpullback_apply, (F.invertible hp).inverse_apply_eq, h, mfderiv_comp 0 hf hg, g0, F.over p hp]
  change (mfderiv IProd J(X) F.chart p) (mfderiv J(G) IProd g 0 (a p.1)) =
    (mfderiv IProd J(X) F.chart p) (orbitVertical a p)
  congr 1
  change mfderiv J(G) IProd (fun v => (p.1,(k ∘ decode G 1) v)) 0 (a p.1) = _
  rw [(mdifferentiableAt_const (c := p.1)).mfderiv_prod hkg.mdifferentiableAt, mfderiv_const, hkg.mfderiv]
  rfl

private theorem ProductFrameAt.jointHol {j : P.Index} {x}
    (F : ProductFrameAt (Y := Y) P j x)
    (actHol : ContMDiff IAct J(Y) ⊤ (fun p : G.carrier × Y.carrier => p.1 • p.2)) :
    ContMDiffAt (J(G).prod J(X)) J(X) ⊤ (fun q : G.model × X.carrier => P.orbit j q.2 q.1)
      (0,x) := by
  let z := F.point
  let K (q : G.model × X.carrier) := (q.1,F.chart.symm q.2)
  let M (q : G.model × (S.carrier × Y.carrier)) := (q.2.1,decode G 1 q.1 • q.2.2)
  have hx : x ∈ F.chart.target :=
    Eq.mp (congrArg (fun w : X.carrier => w ∈ F.chart.target) F.value) (F.chart.map_source F.point_mem)
  have iz : F.chart.symm x = z := (congrArg F.chart.symm F.value).symm.trans (F.chart.left_inv F.point_mem)
  have k0 : K (0,x) = (0,z) := by simp [K,iz]
  have m0 : M (0,z) = z := by simp [M]
  have hg := (F.inverseHol _ hx).contMDiffAt (F.chart.open_target.mem_nhds hx)
  have hk : ContMDiffAt (J(G).prod J(X)) (J(G).prod IProd) ⊤ K (0,x) :=
    contMDiffAt_fst.prodMk (hg.comp (0,x) contMDiffAt_snd)
  have hm : ContMDiffAt (J(G).prod IProd) IProd ⊤ M (0,z) := by
    have H : ContMDiffAt (J(G).prod IProd) IAct ⊤ (fun q : G.model × (S.carrier × Y.carrier) =>
        (decode G 1 q.1,q.2.2)) (0,z) :=
      ((decode_contMDiffAt_zero G 1).comp (0,z) contMDiffAt_fst).prodMk
        (contMDiffAt_snd.comp (0,z) contMDiffAt_snd)
    exact (contMDiffAt_fst.comp (0,z) contMDiffAt_snd).prodMk ((actHol _).comp (0,z) H)
  have hf := (F.forwardHol _ F.point_mem).contMDiffAt (F.chart.open_source.mem_nhds F.point_mem)
  have hp : ContMDiffAt (J(G).prod IProd) J(X) ⊤ (F.chart ∘ M) (0,z) :=
    (show ContMDiffAt IProd J(X) ⊤ F.chart (M (0,z)) by simpa only [m0] using hf).comp (0,z) hm
  have h := (show ContMDiffAt (J(G).prod IProd) J(X) ⊤ (F.chart ∘ M) (K (0,x)) by
    simpa only [k0] using hp).comp (0,x) hk
  apply h.congr_of_eventuallyEq
  have hK : Tendsto K (𝓝 (0,x)) (𝓝 (0,z)) := by
    rw [← k0]
    exact hk.continuousAt
  have rel := (F.orbit z F.point_mem).comp_tendsto hK
  have hnear := (continuous_snd.continuousAt (x := ((0 : G.model),x))).eventually_mem
    (F.chart.open_target.mem_nhds hx)
  filter_upwards [rel,hnear] with q hq hq'
  change P.orbit j (F.chart (F.chart.symm q.2)) q.1 = F.chart (M (K q)) at hq
  rwa [F.chart.right_inv hq'] at hq

/-- Builds the associated Higgs atlas from local holomorphic product frames.
Commutation of the associated fields is a theorem of the action and the
principal Lie bracket. -/
def Atlas.ofProductActions (P : OrbitAtlas S X G.model)
    [LieGroup J(G) ⊤ G.carrier]
    (actHol : ContMDiff IAct J(Y) ⊤ (fun p : G.carrier × Y.carrier => p.1 • p.2))
    (frames : ∀ j x, x ∈ P.patch j → Nonempty (ProductFrameAt (Y := Y) P j x)) :
    Atlas S X G.model := by
  have joint (j) (x) (hx : x ∈ P.patch j) :
      ∃ U : Set (G.model × X.carrier), IsOpen U ∧ (0,x) ∈ U ∧
        ContMDiffOn (J(G).prod J(X)) J(X) ⊤ (fun q : G.model × X.carrier => P.orbit j q.2 q.1) U := by
    have h := (frames j x hx).some.jointHol actHol
    obtain ⟨U,hU,hhol⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp h
    obtain ⟨V,hVU,hopen,hxV⟩ := mem_nhds_iff.mp hU
    exact ⟨V,hopen,hxV,hhol.mono hVU⟩
  refine ⟨P,joint,?_⟩
  intro j a b x hx O hO hxO ha hb hzero
  have mulHol : MDifferentiable IMul J(G) (fun p : G.carrier × G.carrier => p.1 * p.2) :=
    (contMDiff_mul J(G) ⊤).mdifferentiable (by simp)
  let F := (frames j x hx).some
  let U (c : S.carrier → G.model) (z : X.carrier) : X.model := mfderiv J(G) J(X) (P.orbit j z) 0 (c (P.projection z))
  have ho := (P.open_patch j).inter (hO.preimage P.projection.holomorphic.continuous)
  have H c (hc : MDifferentiableOn J(S) J(G) c (O ∩ P.projection '' P.patch j)) :
      MDifferentiableAt J(X) J(X).tangent
        (fun z => (⟨z,U c z⟩ : TangentBundle J(X) X.carrier)) (F.chart F.point) := by
    rw [F.value]
    exact (P.actionHol j (joint j) O hO c hc x ⟨hx,hxO⟩).mdifferentiableAt (ho.mem_nhds ⟨hx,hxO⟩)
  have hd := (F.forwardHol _ F.point_mem).contMDiffAt (F.chart.open_source.mem_nhds F.point_mem)
  have h := mpullback_mlieBracket (H a ha) (H b hb) hd le_top
  rw [(F.pullback_orbit (actHol.mdifferentiable (by simp)) a).mlieBracket_vectorField_eq
    (F.pullback_orbit (actHol.mdifferentiable (by simp)) b)] at h
  have hz : leftBracket G (a F.point.1) (b F.point.1) = 0 := by
    have e := (F.over _ F.point_mem).symm.trans (congrArg P.projection F.value)
    rw [e]
    exact (leftBracket_eq_groupLieAlgebra (G := G) _ _).trans hzero
  have z := orbitVertical_commute mulHol actHol a b F.point.1 F.point.2
    (F.coefficientAt O hO hxO a ha) (F.coefficientAt O hO hxO b hb) hz
  change mlieBracket IProd (orbitVertical a) (orbitVertical b) F.point = 0 at z
  rw [z, mpullback_apply, (F.invertible F.point_mem).inverse_apply_eq, map_zero, F.value] at h
  exact h

/-- Data furnished by holomorphic principal trivializations and a
principal Higgs field. The overlap map on each fiber is the action of the
principal transition function. -/
structure PrincipalProductAtlas (S X G Y : ComplexManifold.{u})
    [Group G.carrier] [MulAction G.carrier Y.carrier] where
  projection : ComplexManifold.HolomorphicMap X S
  surj : Function.Surjective projection
  submersive (x) : Function.Surjective (mfderiv J(X) J(S) projection x)
  Index : Type u
  chart : Index → OpenPartialHomeomorph (S.carrier × Y.carrier) X.carrier
  cover (x) : ∃ j, x ∈ (chart j).target
  forwardHol (j) : ContMDiffOn (J(S).prod J(Y)) J(X) ⊤ (chart j) (chart j).source
  inverseHol (j) : ContMDiffOn J(X) (J(S).prod J(Y)) ⊤ (chart j).symm (chart j).target
  over (j p) (hp : p ∈ (chart j).source) : projection (chart j p) = p.1
  transition : Index → Index → S.carrier → G.carrier
  coordinates (i j p) (hi : p ∈ (chart i).source) (hj : chart i p ∈ (chart j).target) :
    (chart j).symm (chart i p) = (p.1,transition i j p.1 • p.2)
  principal : Index → S.carrier → S.model →L[ℂ] G.model
  principalHol (j) (O : Set S.carrier) (hO : IsOpen O) (v : HiggsMorphisms.Field S)
    (hv : MDifferentiableOn J(S) J(S).tangent
      (fun s => (⟨s,v s⟩ : TangentBundle J(S) S.carrier)) O) :
    MDifferentiableOn J(S) J(G) (fun s => principal j s (v s)) (O ∩ projection '' (chart j).target)
  principalFlat (j x) (hx : x ∈ (chart j).target) (v w : S.model) :
    ⁅principal j (projection x) v, principal j (projection x) w⁆ = 0
  principalChange (i j x) (hi : x ∈ (chart i).target) (hj : x ∈ (chart j).target) :
    (mfderiv J(G) J(G) (fun g => MulAut.conj (transition i j (projection x)) g) 1).comp
      (principal i (projection x)) = principal j (projection x)

namespace PrincipalProductAtlas

variable (A : PrincipalProductAtlas S X G Y)

/-- The actual orbit in a principal trivialization. -/
def orbit (j : A.Index) (x : X.carrier) (v : G.model) : X.carrier :=
  A.chart j (((A.chart j).symm x).1, decode G 1 v • ((A.chart j).symm x).2)

private theorem fiberOrbit_holomorphic
    (ha : ContMDiff IAct J(Y) ⊤ (fun p : G.carrier × Y.carrier => p.1 • p.2))
    (s : S.carrier) (y : Y.carrier) :
    MDifferentiableAt J(G) IProd (fun v : G.model => (s,decode G 1 v • y)) 0 := by
  have hd := (decode_derivative_zero G 1).mdifferentiableAt
  have a : MDifferentiableAt IAct J(Y) (fun p : G.carrier × Y.carrier => p.1 • p.2)
      (decode G 1 0,y) := (ha _).mdifferentiableAt (by simp)
  exact mdifferentiableAt_const.prodMk (a.comp (0 : G.model) (hd.prodMk mdifferentiableAt_const))

private theorem orbit_atZero (j : A.Index) (x : X.carrier) (hx : x ∈ (A.chart j).target) :
    A.orbit j x 0 = x := by
  simpa only [orbit,decode_zero,one_smul,Prod.mk.eta] using (A.chart j).right_inv hx

private theorem orbit_holomorphic
    (actHol : ContMDiff IAct J(Y) ⊤ (fun p : G.carrier × Y.carrier => p.1 • p.2)) (j : A.Index) (x : X.carrier) (hx : x ∈ (A.chart j).target) :
    MDifferentiableAt J(G) J(X) (A.orbit j x) 0 := by
  let p := (A.chart j).symm x
  have hp : p ∈ (A.chart j).source := (A.chart j).map_target hx
  have hp' : (p.1,decode G 1 0 • p.2) ∈ (A.chart j).source := by simpa using hp
  exact ((A.forwardHol j _ hp').contMDiffAt ((A.chart j).open_source.mem_nhds hp')).mdifferentiableAt
    (by simp) |>.comp (0 : G.model) (fiberOrbit_holomorphic actHol p.1 p.2)

private theorem orbit_over
    (actHol : ContMDiff IAct J(Y) ⊤ (fun p : G.carrier × Y.carrier => p.1 • p.2)) (j : A.Index) (x : X.carrier) (hx : x ∈ (A.chart j).target) :
    A.projection ∘ A.orbit j x =ᶠ[𝓝 0] fun _ => A.projection x := by
  let p := (A.chart j).symm x
  have hp : p ∈ (A.chart j).source := (A.chart j).map_target hx
  have h0 : (p.1,decode G 1 0 • p.2) ∈ (A.chart j).source := by simpa using hp
  have base := A.over j p hp
  rw [(A.chart j).right_inv hx] at base
  filter_upwards [(fiberOrbit_holomorphic actHol p.1 p.2).continuousAt.eventually_mem
    ((A.chart j).open_source.mem_nhds h0)] with v hv
  exact (A.over j _ hv).trans base.symm

variable [LieGroup J(G) ⊤ G.carrier]

private theorem change_orbit
    (actHol : ContMDiff IAct J(Y) ⊤ (fun p : G.carrier × Y.carrier => p.1 • p.2)) (i j : A.Index) (x : X.carrier)
    (hi : x ∈ (A.chart i).target) (hj : x ∈ (A.chart j).target) :
    A.orbit i x =ᶠ[𝓝 0] A.orbit j x ∘ conjugationInChart (A.transition i j (A.projection x)) := by
  let p := (A.chart i).symm x
  have hp : p ∈ (A.chart i).source := (A.chart i).map_target hi
  have px : A.chart i p = x := (A.chart i).right_inv hi
  have hpj : A.chart i p ∈ (A.chart j).target := by rw [px]; exact hj
  have base : A.projection x = p.1 :=
    (congrArg A.projection px).symm.trans (A.over i p hp)
  let h := A.transition i j p.1
  have py : (A.chart j).symm x = (p.1, h • p.2) :=
    (congrArg (A.chart j).symm px).symm.trans (A.coordinates i j p hp hpj)
  have hC : ContinuousAt (A.chart i : S.carrier × Y.carrier → X.carrier) p :=
    ((A.forwardHol i _ hp).contMDiffAt ((A.chart i).open_source.mem_nhds hp)).continuousAt
  have hinc : ContinuousAt (fun y : Y.carrier => (p.1,y)) p.2 :=
    continuous_const.continuousAt.prodMk continuous_id.continuousAt
  have hc : ContinuousAt (fun z : Y.carrier => A.chart i (p.1,z)) p.2 :=
    ContinuousAt.comp (g := (A.chart i : S.carrier × Y.carrier → X.carrier))
      (f := fun z : Y.carrier => (p.1,z)) (x := p.2) hC hinc
  have hg : (fun z : Y.carrier => A.chart i (p.1,z)) =ᶠ[𝓝 p.2]
      fun z => A.chart j (p.1,h • z) := by
    filter_upwards [hinc.eventually_mem ((A.chart i).open_source.mem_nhds hp),
      hc.eventually_mem ((A.chart j).open_target.mem_nhds hpj)] with z hz hz'
    have eq := A.coordinates i j (p.1,z) hz hz'
    rw [← eq, (A.chart j).right_inv hz']
  have e := orbit_change_of_fiber_frames (X := X) (actHol.mdifferentiable (by simp)) h p.2
    (fun z => A.chart i (p.1,z)) (fun z => A.chart j (p.1,z)) hg
  change (fun v : G.model => A.chart i (p.1,decode G 1 v • p.2)) =ᶠ[𝓝 0]
    (fun v : G.model => A.chart j (p.1,decode G 1 v • (h • p.2))) ∘ conjugationInChart h at e
  unfold orbit
  rw [py,base]
  exact e

/-- The local orbit and gauge-change data are determined by the charts and
transition functions. -/
def toOrbitAtlas
    (actHol : ContMDiff IAct J(Y) ⊤ (fun p : G.carrier × Y.carrier => p.1 • p.2)) : OrbitAtlas S X G.model where
  projection := A.projection
  surj := A.surj
  submersive := A.submersive
  Index := A.Index
  patch j := (A.chart j).target
  open_patch j := (A.chart j).open_target
  cover := A.cover
  orbit := A.orbit
  atZero := A.orbit_atZero
  orbitHol := A.orbit_holomorphic actHol
  over := A.orbit_over actHol
  principal := A.principal
  principalHol := A.principalHol
  principalFlat := A.principalFlat
  change i j x := conjugationInChart (A.transition i j (A.projection x))
  change_zero i j x _ _ := conjugationInChart_zero _
  change_hol i j x _ _ := (conjugationInChart_derivative (A.transition i j (A.projection x))).differentiableAt
  orbit_change := A.change_orbit actHol
  principal_change i j x hi hj := by
    let g := A.transition i j (A.projection x)
    have h : DifferentiableAt ℂ (conjugationInChart g) 0 := (conjugationInChart_derivative g).differentiableAt
    rw [h.hasFDerivAt.unique (conjugationInChart_derivative g)]
    exact A.principalChange i j x hi hj

/-- The associated Higgs atlas is obtained from the principal atlas with
its ordinary holomorphic action and Higgs field. -/
def toAtlas
    (actHol : ContMDiff IAct J(Y) ⊤ (fun p : G.carrier × Y.carrier => p.1 • p.2)) : Atlas S X G.model :=
  Atlas.ofProductActions (A.toOrbitAtlas actHol) actHol fun j x hx =>
    ⟨{ chart := A.chart j
       point := (A.chart j).symm x
       point_mem := (A.chart j).map_target hx
       value := (A.chart j).right_inv hx
       member := fun _ h => (A.chart j).map_source h
       forwardHol := A.forwardHol j
       inverseHol := A.inverseHol j
       over := A.over j
       orbit := fun p hp => by
         filter_upwards [continuous_snd.continuousAt.eventually_mem ((A.chart j).open_source.mem_nhds hp)]
           with q hq
         change A.orbit j (A.chart j q.2) q.1 = _
         unfold orbit
         rw [(A.chart j).left_inv hq] }⟩

end PrincipalProductAtlas

end NonlinearHodge.PaperGeometry.AssociatedHiggs
