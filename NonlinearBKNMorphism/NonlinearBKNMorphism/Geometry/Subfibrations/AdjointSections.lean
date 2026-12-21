import NonlinearBKNMorphism.Geometry.Subfibrations.HiggsRestriction

/-!
# Faithfulness of the morphism from adjoint sections to vertical fields

The local coefficient at a point is determined by the values of the
infinitesimal action along the entire fiber. No regularity of a family
of coefficients is needed to prove injectivity on each open set.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle

namespace NonlinearBKNMorphism.Subfibrations.Associated

universe u

variable {S G : ComplexManifold.{u}} {P E : Type u}
    [Group G.carrier]
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [ChartedSpace E P]
    {D : Principal S G P E} {Y : ComplexManifold.{u}} [MulAction G.carrier Y.carrier]


local instance faithfulReal (T : ComplexManifold.{u})
    [NormedSpace ℝ T.model] [IsScalarTower ℝ ℂ T.model] :
    IsManifold 𝓘(ℝ,T.model) ∞ T.carrier := realAtlasOfComplex _ _

local instance faithfulFinite (T : ComplexManifold.{u})
    [NormedSpace ℝ T.model] [IsScalarTower ℝ ℂ T.model] :
    FiniteDimensional ℝ T.model := Module.Finite.trans ℂ T.model

namespace Atlas

variable (C : Atlas D Y)
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [FaithfulSMul G.carrier Y.carrier]

local notation "IG" => 𝓘(ℂ,G.model)
local notation "IY" => 𝓘(ℂ,Y.model)
local notation "RG" => 𝓘(ℝ,G.model)
local notation "RY" => 𝓘(ℝ,Y.model)

include C in
theorem infinitesimal_injective :
    Function.Injective (fun a : G.model => fun y : Y.carrier =>
      (show Y.model from mfderiv IG IY (fun g : G.carrier => g • y) 1 a)) := by
  let _ := groupLie D
  let J := fun y : Y.carrier => fun g : G.carrier => g • y
  have h₁ (y) : MDifferentiable IG IY (J y) :=
    C.action.comp (mdifferentiable_id.prodMk mdifferentiable_const)
  have h₂ (y) : MDifferentiable RG RY (J y) :=
    (smooth_of_complex (holomorphic_smooth (h₁ y))).mdifferentiable (by simp)
  have h₃ (y) (g : G.carrier) : ∃ f : Y.carrier → Y.carrier,
      MDifferentiableAt RY RY f (J y 1) ∧ ∀ k, J y (g*k) = f (J y k) := by
    have hd : MDifferentiable IY IY (fun x => g • x) :=
      C.action.comp (mdifferentiable_const.prodMk mdifferentiable_id)
    exact ⟨_,(smooth_of_complex (holomorphic_smooth hd)).mdifferentiable (by simp) _,
      fun k => mul_smul g k y⟩
  intro a b hab
  apply sub_eq_zero.mp
  apply Coupling.Associated.zero_of_separating_family J
    (fun _ _ h => eq_of_smul_eq_smul h) h₂ h₃
  intro y
  let l : G.model →L[ℂ] Y.model := mfderiv IG IY (J y) 1
  exact (real_mfderiv_complex (h₁ y 1) (h₂ y 1) (a-b)).trans
    ((map_sub l _ _).trans (sub_eq_zero.mpr (congrFun hab y)))


end Atlas

variable (C : Atlas D Y)

namespace Atlas

open NonlinearHodge.PaperGeometry.AssociatedHiggs

local notation "B" => 𝓘(ℂ,S.model)
local notation "IY" => 𝓘(ℂ,Y.model)
local notation "IG" => 𝓘(ℂ,G.model)
local notation "M" => 𝓘(ℂ,S.model × Y.model)
local notation "N" => ModelWithCorners.prod B IY

/-- Local expressions for a holomorphic adjoint section on the open set U. -/
structure AdjointSection (U : Set S.carrier) where
  value : S.carrier → S.carrier → G.model
  hol : ∀ i, MDifferentiableOn B IG (value i) (U ∩ (C.frame i).dom)
  change : ∀ i j t, t ∈ U → t ∈ (C.frame i).dom → t ∈ (C.frame j).dom →
    Reduction.ad G ((C.frame j).coord ((C.frame i).sec t)) (value i t) = value j t

variable [C.Holomorphic]

def groupOrbit (i : S.carrier) (x : C.Space) (g : G.carrier) : C.Space :=
  (C.product i).symm (C.proj x,g • (C.product i x).2)

theorem orbit_diff (i : S.carrier) (x : C.Space) (hx : x ∈ (C.product i).source) :
    MDifferentiableAt IG M (C.groupOrbit i x) 1 := by
  let z := fun g : G.carrier => (C.proj x,g • (C.product i x).2)
  have hz : z 1 = C.product i x := Prod.ext rfl (one_smul _ _)
  have hm : MDifferentiable IG N z := mdifferentiable_const.prodMk
    (C.action.comp (mdifferentiable_id.prodMk mdifferentiable_const))
  have he : z 1 ∈ (C.product i).target := by rw [hz]; exact (C.product i).map_source hx
  exact ((C.product_diff ℂ i).mdifferentiableAt_symm he).comp 1 (hm 1)

omit [C.Holomorphic] in
theorem orbit_change (i j : S.carrier) (x : C.Space)
    (hi : x ∈ (C.product i).source) (hj : x ∈ (C.product j).source) :
    let h := (C.frame j).coord ((C.frame i).sec (C.proj x))
    C.groupOrbit i x = C.groupOrbit j x ∘ (fun g => MulAut.conj h g) := by
  intro h
  have hp : C.product j x = (C.proj x,h • (C.product i x).2) := by
    have ht := chart_transition D Y (C.frame i) C.action (C.frame j) (C.product i x) hi hj
    change C.product j ((C.product i).symm (C.product i x)) = _ at ht
    rwa [(C.product i).left_inv hi] at ht
  funext g
  have he : C.product j (C.groupOrbit i x g) =
      (C.proj x,h • (g • (C.product i x).2)) :=
    chart_transition D Y (C.frame i) C.action (C.frame j)
      (C.proj x,g • (C.product i x).2) hi hj
  have hm : C.groupOrbit i x g ∈ (C.product j).source := by
    change C.proj ((C.product i).symm (C.proj x,g • (C.product i x).2)) ∈ (C.frame j).dom
    rw [C.project_inverse i (C.proj x,g • (C.product i x).2) hi]
    exact hj
  refine ((C.product j).left_inv hm).symm.trans ?_
  rw [he]
  change _ = (C.product j).symm (C.proj x,(MulAut.conj h g) • (C.product j x).2)
  rw [hp]
  simp only [MulAut.conj_apply,mul_smul,inv_smul_smul]


variable {U : Set S.carrier}

/-- The inverse-action convention of the manuscript contributes the minus sign. -/
def tau (a : C.AdjointSection U) (x : C.Space) : S.model × Y.model :=
  let t := C.proj x
  mfderiv IG M (C.groupOrbit t x) 1 (-a.value t t)

theorem tau_frame (a : C.AdjointSection U) (i : S.carrier) (x : C.Space)
    (hx : C.proj x ∈ U) (hi : x ∈ (C.product i).source) :
    C.tau a x = mfderiv IG M (C.groupOrbit i x) 1 (-a.value i (C.proj x)) := by
  let _ : LieGroup IG ⊤ G.carrier := analyticLie (D := D)
  let t := C.proj x
  let h := (C.frame i).coord ((C.frame t).sec t)
  have he := C.orbit_change t i x (C.product_cover x) hi
  let m : G.model →L[ℂ] (S.model × Y.model) := mfderiv IG M (C.groupOrbit i x) 1
  have hm : HasMFDerivAt IG M (C.groupOrbit i x) (MulAut.conj h 1) m := by
    rw [map_one]
    exact (C.orbit_diff i x hi).hasMFDerivAt
  have hd := (hm.comp 1 (Reduction.conj_diff (T := G) h 1).hasMFDerivAt).mfderiv
  rw [← he] at hd
  have hc : Reduction.ad G h (-a.value t t) = -a.value i t :=
    (map_neg _ _).trans (congrArg Neg.neg (a.change t i t hx (C.frame t).mem hi))
  exact (DFunLike.congr_fun hd (-a.value t t)).trans (congrArg m hc)

theorem tau_velocity (a : C.AdjointSection U) (i : S.carrier) (x : C.Space)
    (hx : C.proj x ∈ U) (hi : x ∈ (C.product i).source) :
    C.velocity ℂ i x (C.tau a x) =
      ((0 : S.model),show Y.model from
        mfderiv IG IY (fun g : G.carrier => g • (C.product i x).2) 1 (-a.value i (C.proj x))) := by
  let e := C.product i
  let p := fun g : G.carrier => g • (e x).2
  let k := fun g : G.carrier => (C.proj x,p g)
  have hk : k 1 = e x := Prod.ext rfl (one_smul _ _)
  have h₀ : k 1 ∈ e.target := by rw [hk]; exact e.map_source hi
  have hf : C.groupOrbit i x 1 = x := by
    change e.symm (k 1) = x
    rw [hk,e.left_inv hi]
  have hp : MDifferentiable IG IY p :=
    C.action.comp (mdifferentiable_id.prodMk mdifferentiable_const)
  have hh := (hasMFDerivAt_const (I := IG) (I' := B) (C.proj x) (1:G.carrier)).prodMk
    (hp 1).hasMFDerivAt
  have he : HasMFDerivAt M N e (C.groupOrbit i x 1) (C.velocity ℂ i x) := by
    rw [hf]
    exact ((C.product_diff ℂ i).mdifferentiableAt hi).hasMFDerivAt
  have hg : k =ᶠ[𝓝 1] e ∘ C.groupOrbit i x := by
    have ht : ContinuousAt k 1 := hh.continuousAt
    filter_upwards [ht.eventually (e.open_target.eventually_mem h₀)] with t ht'
    exact (e.right_inv ht').symm
  have h := ((he.comp 1 (C.orbit_diff i x hi).hasMFDerivAt).congr_of_eventuallyEq hg
    ).mfderiv.symm.trans hh.mfderiv
  exact (congrArg (C.velocity ℂ i x) (C.tau_frame a i x hx hi)).trans
    (DFunLike.congr_fun h (-a.value i (C.proj x)))

theorem tau_vertical (a : C.AdjointSection U) (x : C.Space) (hx : C.proj x ∈ U) :
    mfderiv M B C.proj x (C.tau a x) = 0 :=
  (C.velocity_fst ℂ _ (C.product_cover x) _).symm.trans
    (congrArg Prod.fst (C.tau_velocity a _ _ hx (C.product_cover x)))


theorem tau_hol (a : C.AdjointSection U) (hU : IsOpen U) :
    MDifferentiableOn M (ModelWithCorners.tangent M)
      (fun x => (⟨x,C.tau a x⟩ : TangentBundle M C.Space)) (C.proj ⁻¹' U) := by
  intro x hx
  let s := C.proj x
  let e := C.product s
  let f := fun p : S.carrier × Y.carrier =>
    (⟨p,orbitVertical (G := G) (Y := Y) (S := S) (fun z => -a.value s z) p⟩ :
      TangentBundle N _)
  have he : x ∈ e.source := C.product_cover x
  have hs : (e x).1 ∈ U ∩ (C.frame s).dom := ⟨hx,(C.frame s).mem⟩
  have hd : MDifferentiableAt B IG (fun z => -a.value s z) (e x).1 :=
    ((a.hol s).mdifferentiableAt ((hU.inter (C.frame s).open_dom).mem_nhds hs)).neg
  have hf : MDifferentiableAt N (ModelWithCorners.tangent N) f (e x) :=
    orbitVertical_holomorphicAt (S := S) (G := G) (Y := Y) (C.analyticAction) _ _ hd
  have hi := (C.analyticInverse s).contMDiffAt
    (e.open_target.mem_nhds (e.map_source he))
  have ht : ContMDiffAt (ModelWithCorners.tangent N) (ModelWithCorners.tangent M) 1
      (tangentMap N M e.symm) (f (e x)) :=
    hi.contMDiffAt_tangentMap (by simp)
  have hg := hf.comp x ((C.product_diff ℂ s).mdifferentiableAt he)
  apply MDifferentiableAt.mdifferentiableWithinAt
  refine ((ht.mdifferentiableAt one_ne_zero).comp x hg).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.eventually_mem he,
    (hU.preimage C.holomorphic_proj.continuous).eventually_mem hx] with z hz hz'
  have hw : (show S.model × Y.model from mfderiv N M e.symm (e z) (f (e z)).2) =
      C.tau a z := by
    have h := C.tau_velocity a s z hz' hz
    exact (congrArg (show (S.model × Y.model) →L[ℂ] (S.model × Y.model) from
      mfderiv N M e.symm (e z)) h.symm).trans
        (DFunLike.congr_fun ((C.product_diff ℂ s).symm_comp_deriv hz) (C.tau a z))
  change (⟨z,C.tau a z⟩ : TangentBundle M C.Space) =
    ⟨e.symm (e z),show S.model × Y.model from mfderiv N M e.symm (e z) (f (e z)).2⟩
  rw [e.left_inv hz]
  exact congrArg (fun v : S.model × Y.model => (⟨z,v⟩ : TangentBundle M C.Space)) hw.symm


section Operations

variable {W : Set S.carrier}

omit [C.Holomorphic] in
def AdjointSection.restrict (a : C.AdjointSection U) (h : W ⊆ U) :
    C.AdjointSection W where
  value := a.value
  hol i := (a.hol i).mono (inter_subset_inter h Subset.rfl)
  change i j t ht := a.change i j t (h ht)

omit [C.Holomorphic] in
def AdjointSection.add (a b : C.AdjointSection U) :
    C.AdjointSection U where
  value i s := a.value i s + b.value i s
  hol i := (a.hol i).add (b.hol i)
  change i j t ht hi hj := (map_add _ _ _).trans
    (congrArg₂ (· + ·) (a.change i j t ht hi hj) (b.change i j t ht hi hj))

omit [C.Holomorphic] in
def AdjointSection.scale (r : S.carrier → ℂ) (hr : MDifferentiableOn B 𝓘(ℂ,ℂ) r U)
    (a : C.AdjointSection U) : C.AdjointSection U where
  value i s := r s • a.value i s
  hol i := (hr.mono inter_subset_left).smul (a.hol i)
  change i j t ht hi hj := (map_smul _ _ _).trans
    (congrArg (fun v : G.model => r t • v) (a.change i j t ht hi hj))

omit [C.Holomorphic] in
theorem tau_restrict (a : C.AdjointSection U) (h : W ⊆ U) :
    C.tau (AdjointSection.restrict C a h) = C.tau a := rfl

omit [C.Holomorphic] in
theorem tau_add (a b : C.AdjointSection U) (x : C.Space) :
    C.tau (AdjointSection.add C a b) x = C.tau a x + C.tau b x := by
  let s := C.proj x
  let l : G.model →L[ℂ] (S.model × Y.model) := mfderiv IG M (C.groupOrbit s x) 1
  change l (-(a.value s s + b.value s s)) = l (-a.value s s) + l (-b.value s s)
  rw [neg_add,map_add]

omit [C.Holomorphic] in
theorem tau_scale (r : S.carrier → ℂ) (hr : MDifferentiableOn B 𝓘(ℂ,ℂ) r U)
    (a : C.AdjointSection U) (x : C.Space) :
    C.tau (AdjointSection.scale C r hr a) x = r (C.proj x) • C.tau a x := by
  let s := C.proj x
  let l : G.model →L[ℂ] (S.model × Y.model) := mfderiv IG M (C.groupOrbit s x) 1
  change l (-(r s • a.value s s)) = r s • l (-a.value s s)
  rw [← smul_neg,map_smul]

end Operations


section Higgs

variable (Φ : C.PrincipalField)
    (v : HiggsMorphisms.Field S)

/-- The sign converts the orbit convention used to glue the field in
the first article into the inverse-action convention. -/
def contraction (hU : IsOpen U) (hv : MDifferentiableOn B (ModelWithCorners.tangent B)
      (fun t => (⟨t,v t⟩ : TangentBundle B S.carrier)) U) :
    C.AdjointSection U where
  value i t := -Φ.parameter i t (v t)
  hol i := (Φ.hol i U hU v hv).neg
  change i j t _ hi hj := (map_neg _ _).trans
    (congrArg Neg.neg (DFunLike.congr_fun (Φ.change i j t hi hj) (v t)))

theorem contraction_tau [Nonempty Y.carrier] (hU : IsOpen U)
    (hv : MDifferentiableOn B (ModelWithCorners.tangent B)
      (fun t => (⟨t,v t⟩ : TangentBundle B S.carrier)) U) (x : C.Space)
    (hx : C.proj x ∈ U) :
    C.tau (C.contraction Φ v hU hv) x =
      (C.associatedObject Φ).theta x (v (C.proj x)) := by
  let s := C.proj x
  have h := C.tau_velocity (C.contraction Φ v hU hv) s x hx (C.product_cover x)
  have h' := C.field_velocity Φ s (C.product_cover x) (v s)
  apply ((C.product_diff ℂ s).mfderiv (C.product_cover x)).injective
  refine h.trans (Eq.trans ?_ h'.symm)
  let l : G.model →L[ℂ] Y.model :=
    mfderiv IG IY (fun g : G.carrier => g • (C.product s x).2) 1
  exact Prod.ext rfl (congrArg l (neg_neg (Φ.parameter s s (v s))))

end Higgs


variable [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [FaithfulSMul G.carrier Y.carrier]

theorem tau_injective {a b : C.AdjointSection U}
    (h : EqOn (C.tau a) (C.tau b) (C.proj ⁻¹' U)) (i : S.carrier) :
    EqOn (a.value i) (b.value i) (U ∩ (C.frame i).dom) := by
  intro s hs
  apply neg_injective
  apply C.infinitesimal_injective
  funext y
  let x := (C.product i).symm (s,y)
  have he : C.product i x = (s,y) :=
    (C.product i).right_inv (show (s,y) ∈ (C.product i).target from ⟨hs.2,mem_univ _⟩)
  have hp : C.proj x = s := congrArg Prod.fst he
  have hx : C.proj x ∈ U := by rw [hp]; exact hs.1
  have hi : x ∈ (C.product i).source := by rw [C.product_source,hp]; exact hs.2
  have ha := C.tau_velocity a i x hx hi
  have hb := C.tau_velocity b i x hx hi
  rw [he,hp] at ha hb
  exact congrArg Prod.snd (ha.symm.trans
    ((congrArg (C.velocity ℂ i x) (h hx)).trans hb))


/-- Equality of local sections is tested on the actual chart domains.
This removes the irrelevant values of the representative outside U. -/
theorem tau_eqOn_iff (a b : C.AdjointSection U) :
    EqOn (C.tau a) (C.tau b) (C.proj ⁻¹' U) ↔
      ∀ i, EqOn (a.value i) (b.value i) (U ∩ (C.frame i).dom) := by
  refine ⟨C.tau_injective,?_⟩
  intro h x hx
  let s := C.proj x
  have he : a.value s s = b.value s s := h s ⟨hx,(C.frame s).mem⟩
  exact congrArg (fun w : G.model => (show S.model × Y.model from
    mfderiv IG M (C.groupOrbit s x) 1 (-w))) he

end Atlas
end NonlinearBKNMorphism.Subfibrations.Associated
