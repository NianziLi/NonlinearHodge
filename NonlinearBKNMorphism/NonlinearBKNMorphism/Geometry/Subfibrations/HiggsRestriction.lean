import NonlinearBKNMorphism.Geometry.Subfibrations.HiggsLieRestriction

/-!
# Restricting a principal Higgs field to a holomorphic reduction

The condition at the centers of the chosen frames determines a field
on the entire reduced atlas. Adjoint transitions extend the coefficient
over each full domain, even though the adapted ambient chart may be
smaller. The bracket and its vanishing are preserved by the genuine
Lie differential.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle

namespace NonlinearBKNMorphism.Subfibrations.Associated

universe u

variable {S G H : ComplexManifold.{u}} {P E Q F : Type u}
    [Group G.carrier] [Group H.carrier]
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedSpace ℝ H.model] [IsScalarTower ℝ ℂ H.model]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Q] [ChartedSpace F Q]
    {A : Principal S H Q F} {D : Principal S G P E}


open NonlinearHodge.PaperGeometry.AssociatedHiggs

local instance restrictedBracket (T : ComplexManifold.{u}) [Group T.carrier] :
    Bracket T.model T.model := groupTangentBracket T

variable {Y Z : ComplexManifold.{u}}
    [MulAction G.carrier Y.carrier] [MulAction H.carrier Z.carrier]
    (R : Reduction A D) (C : Atlas A Z) (ha : HolomorphicAction G Y)

local notation "B" => 𝓘(ℂ,S.model)
local notation "IG" => 𝓘(ℂ,G.model)
local notation "IH" => 𝓘(ℂ,H.model)

namespace Reduction

variable (Φ : (R.ambient C ha).PrincipalField)

/-- The fiberwise condition in Definition 5.15. -/
def HiggsPreserved : Prop :=
  ∀ (s : S.carrier) (v : S.model), ∃ a : H.model, R.dgroup a = Φ.parameter s s v

/-- Equality on the actual domains of the ambient principal atlas. -/
def HiggsRestricts (Ψ : C.PrincipalField) : Prop :=
  ∀ (j t : S.carrier), t ∈ ((R.ambient C ha).frame j).dom →
    ∀ v : S.model, R.dgroup (Ψ.parameter j t v) = Φ.parameter j t v

def change (i j t : S.carrier) := (C.frame j).coord ((C.frame i).sec t)

theorem change_cocycle (i j k t : S.carrier) (hi : t ∈ (C.frame i).dom)
    (hj : t ∈ (C.frame j).dom) (hk : t ∈ (C.frame k).dom) :
    change C j k t * change C i j t = change C i k t := by
  have hp : A.proj ((C.frame i).sec t) ∈ (C.frame j).dom := by
    rw [(C.frame i).over t hi]; exact hj
  have hr := (C.frame j).recover ((C.frame i).sec t) hp
  rw [(C.frame i).over _ hi] at hr
  unfold change
  rw [← coord_right A (C.frame k) ((C.frame j).sec t)
    (by rw [(C.frame j).over t hj]; exact hk),hr]

theorem change_ambient (i j t : S.carrier) (hi : t ∈ (C.frame i).dom)
    (hj : t ∈ ((R.ambient C ha).frame j).dom) :
    ((R.ambient C ha).frame j).coord (((R.ambient C ha).frame i).sec t) =
      R.group (change C i j t) :=
  R.adapted_coord _ _ (by rw [(C.frame i).over _ hi]; exact hj)

variable (l : G.model →L[ℂ] H.model)

def restrictCoeff (j t : S.carrier) : S.model →L[ℂ] H.model :=
  (ad H (change C t j t)).comp (l.comp (Φ.parameter t t))

theorem restrictCoeff_change (i j t : S.carrier) (hi : t ∈ (C.frame i).dom)
    (hj : t ∈ (C.frame j).dom) (v : S.model) :
    ad H (change C i j t) (R.restrictCoeff C ha Φ l i t v) =
      R.restrictCoeff C ha Φ l j t v := by
  let _ : LieGroup IH ⊤ H.carrier := Atlas.analyticLie (D := A)
  exact (ad_mul (T := H) _ _ _).symm.trans
    (congrArg (fun g => ad H g (l (Φ.parameter t t v)))
      (change_cocycle C t i j t (C.frame t).mem hi hj))


variable (hl : ∀ a, l (R.dgroup a) = a) (hΦ : R.HiggsPreserved C ha Φ)

include hl hΦ in
theorem restrictCoeff_restricts (j t : S.carrier)
    (ht : t ∈ ((R.ambient C ha).frame j).dom) (v : S.model) :
    R.dgroup (R.restrictCoeff C ha Φ l j t v) = Φ.parameter j t v := by
  let T := R.ambient C ha
  obtain ⟨a,hv⟩ := hΦ t v
  have hw : R.dgroup (l (Φ.parameter t t v)) = Φ.parameter t t v := by rw [← hv,hl]
  have hc : ad G ((T.frame j).coord ((T.frame t).sec t)) (Φ.parameter t t v) =
      Φ.parameter j t v := DFunLike.congr_fun (Φ.change t j t (T.frame t).mem ht) v
  rw [R.change_ambient C ha t j t (C.frame t).mem ht] at hc
  exact (R.dgroup_ad (change C t j t) _).trans
    ((congrArg (ad G (R.group (change C t j t))) hw).trans hc)

include hl hΦ in
theorem restrictCoeff_hol [C.Holomorphic]
    (j : S.carrier) (O : Set S.carrier) (hO : IsOpen O) (v : HiggsMorphisms.Field S)
    (hv : MDifferentiableOn B (ModelWithCorners.tangent B)
      (fun t => (⟨t,v t⟩ : TangentBundle B S.carrier)) O) :
    MDifferentiableOn B IH
      (fun t => R.restrictCoeff C ha Φ l j t (v t)) (O ∩ (C.frame j).dom) := by
  let _ : LieGroup IH ⊤ H.carrier := Atlas.analyticLie (D := A)
  let T := R.ambient C ha
  intro t ht
  have ht₁ : t ∈ O ∩ (T.frame t).dom := ⟨ht.1,(T.frame t).mem⟩
  have ht₂ : t ∈ (C.frame t).dom ∩ (C.frame j).dom := ⟨(C.frame t).mem,ht.2⟩
  have h₁ := (holomorphic_smoothOn (hO.inter (T.frame t).open_dom)
    (Φ.hol t O hO v hv)).contMDiffAt
      ((hO.inter (T.frame t).open_dom).mem_nhds ht₁)
  have h₂ : ContMDiffAt B IH ∞ (change C t j) t :=
    (holomorphic_smoothOn ((C.frame t).open_dom.inter (C.frame j).open_dom)
      (Atlas.Holomorphic.changeHol (C := C) t j)).contMDiffAt
      (((C.frame t).open_dom.inter (C.frame j).open_dom).mem_nhds ht₂)
  have h₃ : ContMDiffAt B IH ∞ (fun z => l (Φ.parameter t z (v z))) t :=
    (l.contMDiff _).comp t h₁
  have h₄ := ad_smooth (T := H) (X := S) h₂ h₃
  apply MDifferentiableAt.mdifferentiableWithinAt
  refine (h₄.mdifferentiableAt (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [(T.frame t).open_dom.eventually_mem (T.frame t).mem,
    (C.frame j).open_dom.eventually_mem ht.2] with z hz hz'
  have he := R.restrictCoeff_restricts C ha Φ l hl hΦ t z hz (v z)
  exact (R.restrictCoeff_change C ha Φ l t j z hz.1 hz' (v z)).symm.trans
    (congrArg (ad H (change C t j z))
      ((hl _).symm.trans (congrArg l he)))

include hl hΦ in
theorem restrictCoeff_flat (j t : S.carrier) (ht : t ∈ (C.frame j).dom)
    (v w : S.model) :
    ⁅R.restrictCoeff C ha Φ l j t v,R.restrictCoeff C ha Φ l j t w⁆ = 0 := by
  let _ : LieGroup IH ⊤ H.carrier := Atlas.analyticLie (D := A)
  let g := change C t j t
  let c := R.restrictCoeff C ha Φ l t t
  have hd : Function.Injective R.dgroup :=
    Function.LeftInverse.injective (show Function.LeftInverse l R.dgroup from hl)
  have he : ⁅c v,c w⁆ = 0 := by
    apply hd
    rw [R.dgroup_bracket,map_zero]
    have h₁ (u) : R.dgroup (c u) = Φ.parameter t t u :=
      R.restrictCoeff_restricts C ha Φ l hl hΦ t t
        (((R.ambient C ha).frame t).mem) u
    rw [h₁,h₁]
    exact Φ.flat t t (((R.ambient C ha).frame t).mem) v w
  have h₁ (u) := R.restrictCoeff_change C ha Φ l t j t (C.frame t).mem ht u
  rw [← h₁,← h₁]
  have h₂ : ad H g ⁅c v,c w⁆ = ⁅ad H g (c v),ad H g (c w)⁆ :=
    group_bracket (G := H) (H := H) A.holMul A.holMul (MulAut.conj g).toMonoidHom
      (conj_diff (T := H) g) _ _
  exact h₂.symm.trans ((congrArg (ad H g) he).trans (map_zero _))


def restricted [C.Holomorphic] (hl : ∀ a, l (R.dgroup a) = a)
    (hΦ : R.HiggsPreserved C ha Φ) : C.PrincipalField where
  parameter := R.restrictCoeff C ha Φ l
  hol := R.restrictCoeff_hol C ha Φ l hl hΦ
  flat := R.restrictCoeff_flat C ha Φ l hl hΦ
  change i j t hi hj := ContinuousLinearMap.ext
    (R.restrictCoeff_change C ha Φ l i j t hi hj)

theorem preserves_of_higgsRestricts (Ψ : C.PrincipalField)
    (hΨ : R.HiggsRestricts C ha Φ Ψ) : R.HiggsPreserved C ha Φ :=
  fun s v => ⟨Ψ.parameter s s v,hΨ s s (((R.ambient C ha).frame s).mem) v⟩

theorem higgsRestriction_iff [C.Holomorphic] (hι : Function.Injective R.group) :
    R.HiggsPreserved C ha Φ ↔ ∃ Ψ : C.PrincipalField, R.HiggsRestricts C ha Φ Ψ := by
  constructor
  · intro h
    obtain ⟨m,hm⟩ := R.dgroup.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (R.dgroup_injective hι))
    let p := m.toContinuousLinearMap
    have hp (a : H.model) : p (R.dgroup a) = a := LinearMap.congr_fun hm a
    exact ⟨R.restricted C ha Φ p hp h,R.restrictCoeff_restricts C ha Φ p hp h⟩
  · rintro ⟨Ψ,hΨ⟩
    exact R.preserves_of_higgsRestricts C ha Φ Ψ hΨ

/-- Local representatives are unique on their domains. No assertion is
made about the arbitrary extension of a coefficient outside its chart. -/
theorem higgsRestriction_unique (hι : Function.Injective R.group)
    {Ψ Ψ' : C.PrincipalField} (h : R.HiggsRestricts C ha Φ Ψ)
    (h' : R.HiggsRestricts C ha Φ Ψ') (j t : S.carrier) (ht : t ∈ (C.frame j).dom) :
    Ψ.parameter j t = Ψ'.parameter j t := by
  have hx := ((R.ambient C ha).frame t).mem
  have he : Ψ.parameter t t = Ψ'.parameter t t :=
    ContinuousLinearMap.ext fun v => R.dgroup_injective hι
      ((h t t hx v).trans (h' t t hx v).symm)
  exact (Ψ.change t j t (C.frame t).mem ht).symm.trans
    ((congrArg (fun l => (ad H (change C t j t)).comp l) he).trans
      (Ψ'.change t j t (C.frame t).mem ht))


namespace FiberMap

variable {R} (i : R.FiberMap Z Y) [C.Holomorphic] [Nonempty Y.carrier] [Nonempty Z.carrier]

local notation "M" => 𝓘(ℂ,S.model × Z.model)
local notation "N" => 𝓘(ℂ,S.model × Y.model)

/-- The actual glued Higgs fields of the two associated bundles are
related by the holomorphic map of orbit quotients. -/
theorem higgs_intertwines (Ψ : C.PrincipalField) (hΨ : R.HiggsRestricts C ha Φ Ψ)
    (x : C.Space) (v : S.model) :
    mfderiv M N (i.induced C ha) x ((C.associatedObject Ψ).theta x v) =
      ((R.ambient C ha).associatedObject Φ).theta (i.induced C ha x) v := by
  let s := C.proj x
  let T := R.ambient C ha
  let y := i.induced C ha x
  let z := (C.product s x).2
  have hx : C.proj x ∈ (R.adapted (C.frame s)).dom := (R.adapted (C.frame s)).mem
  have hy : y ∈ (T.product s).source := by
    change (R.ambient C ha).proj (i.induced C ha x) ∈ (R.adapted (C.frame s)).dom
    rwa [i.over]
  have h := T.field_velocity Φ s hy v
  have he : T.product s y = (s,i.incl z) := i.induced_product C ha s hx
  have hp : T.proj y = s := i.over C ha x
  rw [he,hp] at h
  apply ((T.product_diff ℂ s).mfderiv hy).injective
  refine (i.velocity_induced C ha ℂ i.hol s hx _).trans (Eq.trans ?_ h.symm)
  have hm := C.field_velocity Ψ s (C.product_cover x) v
  refine (congrArg (fun p : S.model × Z.model =>
    (p.1,show Y.model from mfderiv 𝓘(ℂ,Z.model) 𝓘(ℂ,Y.model) i.incl z p.2)) hm).trans ?_
  exact Prod.ext rfl ((i.orbit_related C ha z (Ψ.parameter s s v)).trans
    (congrArg (fun a : G.model => show Y.model from
      mfderiv IG 𝓘(ℂ,Y.model) (fun g : G.carrier => g • i.incl z) 1 a)
      (hΨ s s ((T.frame s).mem) v)))

end FiberMap
end Reduction
end NonlinearBKNMorphism.Subfibrations.Associated
