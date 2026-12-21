import NonlinearBKNMorphism.Geometry.KahlerFibrations.PrincipalAxes

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426

namespace ComplexFiberBundle.Geometry.KahlerFibrations.Reduction

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {J K D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}


open Axes

namespace WeakReduction

variable (i : WeakReduction π J K D R)

private theorem mixedChain {Z : ComplexManifold.{0}} {f : R → P.carrier}
    {g : P.carrier → Z.carrier} {r : R}
    (hg : MDifferentiableAt 𝓘(ℂ,P.model) 𝓘(ℂ,Z.model) g (f r))
    (hf : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,P.model) f r) (u : D) :
    tangentD ℂ P.model Z.model g (f r) (tangentD ℝ D P.model f r u) =
      tangentD ℝ D Z.model (g ∘ f) r u := by
  have he : tangentD ℝ D Z.model (g ∘ f) r =
      ((tangentD ℂ P.model Z.model g (f r)).restrictScalars ℝ).comp
        (tangentD ℝ D P.model f r) := by
    unfold tangentD
    apply HasMFDerivAt.mfderiv
    refine HasMFDerivAt.comp r ?_ hf.hasMFDerivAt
    exact ⟨hg.hasMFDerivAt.1, hg.hasMFDerivAt.2.restrictScalars ℝ⟩
  exact congrArg (fun L : D →L[ℝ] Z.model => L u) he.symm

theorem base_di (r : R) (v : D) :
    base π (i.inc r) (i.di r v) = base i.bundle r v := by
  have hd := mixedChain (P := P) (Z := S) ((π.regularProj _).mdifferentiableAt (by simp))
      ((i.smooth r).mdifferentiableAt (by simp)) v
  rw [show π.proj ∘ i.inc = i.bundle.proj from funext i.over] at hd
  exact hd

theorem di_orbit (r : R) (ξ : K) :
    i.di r (i.orbit r ξ) = Axes.orbit π (i.inc r) (i.dhom ξ) := by
  have h₁ := chain ((i.smooth _).mdifferentiableAt (by simp)) (orbitDiff i.bundle r 1) ξ
  have h₂ := mixedChain (P := H) (Z := P) (orbitDiff π (i.inc r) _)
    ((i.homSmooth 1).mdifferentiableAt (by simp)) ξ
  rw [i.bundle.rightOne, show i.inc ∘ (fun k => i.bundle.act (r,k)) =
      (fun k => π.act (i.inc r,k)) ∘ (fun k => i.hom k) from funext (i.intertwines r)] at h₁
  rw [map_one] at h₂
  exact h₁.trans h₂.symm

theorem di_right (k : J) (r : R) (u : D) :
    i.di (i.bundle.act (r,k)) (right i.bundle k r u) = right π (i.hom k) (i.inc r) (i.di r u) := by
  have h₁ := chain ((i.smooth _).mdifferentiableAt (by simp)) (rightDiff i.bundle k r) u
  have h₂ := mixedChain (P := P) (Z := P) (rightDiff π (i.hom k) _)
    ((i.smooth r).mdifferentiableAt (by simp)) u
  rw [show i.inc ∘ (fun q => i.bundle.act (q,k)) =
      (fun q => π.act (q,i.hom k)) ∘ i.inc from funext fun q => i.intertwines q k] at h₁
  exact h₁.trans h₂.symm

variable [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] [LieGroup 𝓘(ℝ,K) ∞ J]

/-- On the restricted principal bundle, imaginary fundamental
directions complement the entire tangent space of the reduction. -/
theorem split_tangent (hs : i.split) (r : R) : i.tangentSplit r := by
  constructor
  · rintro ⟨u,a⟩ ⟨v,b⟩ h
    change i.di r u + Complex.I • i.di r (i.orbit r a) =
      i.di r v + Complex.I • i.di r (i.orbit r b) at h
    have hp := congrArg (base π (i.inc r)) h
    simp only [map_add,map_smul,i.base_di,show i.orbit r = Axes.orbit i.bundle r from rfl,
      base_orbit,smul_zero,add_zero] at hp
    obtain ⟨ξ,hξ⟩ := vertical i.bundle r (u-v) (by rw [map_sub,hp,sub_self])
    have he : i.di r (i.orbit r ξ) + Complex.I • i.di r (i.orbit r a) =
        Complex.I • i.di r (i.orbit r b) := by
      change i.orbit r ξ = _ at hξ
      rw [hξ,map_sub]
      exact (sub_add_eq_add_sub _ _ _).trans ((congrArg (· - i.di r v) h).trans
        (add_sub_cancel_left _ _))
    rw [i.di_orbit,i.di_orbit,i.di_orbit,← map_smul,← map_add,← map_smul (Axes.orbit π (i.inc r))] at he
    have hpair : (ξ,a) = (0,b) := hs.injective (by
      change i.dhom ξ + Complex.I • i.dhom a = i.dhom 0 + Complex.I • i.dhom b
      rw [map_zero,zero_add]
      exact orbit_injective π (i.inc r) he)
    have hξ0 := congrArg Prod.fst hpair
    change ξ = 0 at hξ0
    rw [hξ0,map_zero] at hξ
    exact Prod.ext (sub_eq_zero.mp hξ.symm) (show a = b from congrArg Prod.snd hpair)
  · intro w
    obtain ⟨u,hu⟩ := base_onto i.bundle r (base π (i.inc r) w)
    obtain ⟨ξ,hξ⟩ := vertical π (i.inc r) (w - i.di r u) (by rw [map_sub,i.base_di,hu,sub_self])
    obtain ⟨⟨a,b⟩,he⟩ := hs.surjective ξ
    change i.dhom a + Complex.I • i.dhom b = ξ at he
    rw [← he,map_add,map_smul] at hξ
    refine ⟨(u + i.orbit r a,b),?_⟩
    change i.di r (u + i.orbit r a) + Complex.I • i.di r (i.orbit r b) = w
    rw [map_add,i.di_orbit,i.di_orbit,add_assoc,hξ,add_sub_cancel]

/-- Horizontal vectors in the reduction are detected by the second
membership condition, after writing the vector as a reduced tangent. -/
def horizontal (r : R) (u : D) : Prop := ∃ v, i.di r v = Complex.I • i.di r u

theorem lift_exists (hs : i.split) (r : R) (b : S.model) :
    ∃ u, base i.bundle r u = b ∧ i.horizontal r u := by
  obtain ⟨v,hv⟩ := base_onto i.bundle r b
  obtain ⟨⟨u,ξ⟩,hξ⟩ := (i.split_tangent hs r).surjective (Complex.I • i.di r v)
  change i.di r u + Complex.I • i.di r (i.orbit r ξ) = Complex.I • i.di r v at hξ
  refine ⟨v - i.orbit r ξ,?_,u,?_⟩
  · rw [map_sub,hv,show i.orbit r = Axes.orbit i.bundle r from rfl,base_orbit,sub_zero]
  · rw [map_sub,smul_sub]
    exact eq_sub_of_add_eq hξ

theorem lift_unique (hs : i.split) {r : R} {u v : D}
    (hu : i.horizontal r u) (hv : i.horizontal r v)
    (he : base i.bundle r u = base i.bundle r v) : u = v := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  obtain ⟨ξ,hξ⟩ := vertical i.bundle r (u - v) (by rw [map_sub,he,sub_self])
  change i.orbit r ξ = _ at hξ
  have hp : (x,(0 : K)) = (y,ξ) := (i.split_tangent hs r).injective (by
    change i.di r x + Complex.I • i.di r (i.orbit r 0) =
      i.di r y + Complex.I • i.di r (i.orbit r ξ)
    rw [hx,hy,map_zero,map_zero,smul_zero,add_zero,hξ,map_sub,smul_sub,add_sub_cancel])
  have h0 : (0 : K) = ξ := congrArg Prod.snd hp
  rw [← h0,map_zero] at hξ
  exact sub_eq_zero.mp hξ.symm

def lift (hs : i.split) (r : R) (b : S.model) : D := (i.lift_exists hs r b).choose

theorem base_lift (hs : i.split) (r : R) (b : S.model) :
    base i.bundle r (i.lift hs r b) = b := (i.lift_exists hs r b).choose_spec.1

theorem lift_horizontal (hs : i.split) (r : R) (b : S.model) :
    i.horizontal r (i.lift hs r b) := (i.lift_exists hs r b).choose_spec.2

theorem lift_add (hs : i.split) (r : R) (b c : S.model) :
    i.lift hs r (b+c) = i.lift hs r b + i.lift hs r c := by
  apply i.lift_unique hs (i.lift_horizontal hs r _)
  · obtain ⟨u,hu⟩ := i.lift_horizontal hs r b
    obtain ⟨v,hv⟩ := i.lift_horizontal hs r c
    exact ⟨u+v,by rw [map_add,hu,hv,map_add,smul_add]⟩
  · rw [map_add,i.base_lift,i.base_lift,i.base_lift]

theorem lift_smul (hs : i.split) (r : R) (a : ℝ) (b : S.model) :
    i.lift hs r (a • b) = a • i.lift hs r b := by
  apply i.lift_unique hs (i.lift_horizontal hs r _)
  · obtain ⟨u,hu⟩ := i.lift_horizontal hs r b
    exact ⟨a • u,by rw [map_smul,hu,map_smul,smul_comm]⟩
  · rw [map_smul,i.base_lift,i.base_lift]

theorem lift_I (hs : i.split) (r : R) (b : S.model) :
    i.di r (i.lift hs r (Complex.I • b)) = Complex.I • i.di r (i.lift hs r b) := by
  obtain ⟨v,hv⟩ := i.lift_horizontal hs r b
  have he : i.lift hs r (Complex.I • b) = v := by
    apply i.lift_unique hs (i.lift_horizontal hs r _)
    · exact ⟨- i.lift hs r b,by rw [map_neg,hv,smul_smul,Complex.I_mul_I,neg_one_smul]⟩
    · rw [i.base_lift,← i.base_di r v,hv,map_smul,i.base_di,i.base_lift]
  rw [he,hv]

theorem lift_invariant (hs : i.split) (k : J) (r : R) (b : S.model) :
    right i.bundle k r (i.lift hs r b) = i.lift hs (i.bundle.act (r,k)) b := by
  refine i.lift_unique hs ?_ (i.lift_horizontal hs _ b) ?_
  · obtain ⟨v,hv⟩ := i.lift_horizontal hs r b
    exact ⟨right i.bundle k r v,by rw [i.di_right,hv,map_smul,i.di_right]⟩
  · rw [base_right,i.base_lift,i.base_lift]

end WeakReduction

end ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
end

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426

namespace ComplexFiberBundle.Geometry.KahlerFibrations.Reduction

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {J K D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}


open Axes

namespace WeakReduction

variable (i : WeakReduction π J K D R)
    [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] [LieGroup 𝓘(ℝ,K) ∞ J]

theorem lift_complex_smul (hs : i.split) (r : R) (a : ℂ) (b : S.model) :
    i.di r (i.lift hs r (a • b)) = a • i.di r (i.lift hs r b) := by
  rw [← Complex.re_add_im a]
  simp only [add_smul,mul_smul,Complex.coe_smul,i.lift_add,i.lift_smul,map_add,map_smul,i.lift_I]

omit [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] [LieGroup 𝓘(ℝ,K) ∞ J] in
theorem represented (p : P.carrier) :
    ∃ (r : R) (g : H.carrier), π.act (i.inc r,g) = p := by
  obtain ⟨O,σ,τ,_,hp,hσ,_⟩ := i.bundle.frames (π.proj p)
  refine ⟨σ (π.proj p),(π.torsor _ p ?_).exists⟩
  rw [i.over,(hσ _ hp).1]

theorem independent (hs : i.split) (r s : R) (g h : H.carrier)
    (he : π.act (i.inc r,g) = π.act (i.inc s,h)) (b : S.model) :
    right π g (i.inc r) (i.di r (i.lift hs r b)) =
      right π h (i.inc s) (i.di s (i.lift hs s b)) := by
  have eq := congrArg π.proj he
  rw [π.over,π.over,i.over,i.over] at eq
  obtain ⟨k,hk,_⟩ := i.bundle.torsor r s eq
  subst s
  have hg : g = i.hom k * h := by
    rw [i.intertwines,π.rightMul] at he
    exact (π.torsor (i.inc r) _ (π.over (i.inc r) g).symm).unique rfl he.symm
  rw [hg,← i.lift_invariant,i.di_right,i.intertwines,right_mul]

/-- The invariant extension of the intersection lift. -/
def transport (hs : i.split) (p : P.carrier) (b : S.model) : P.model :=
  let r := (i.represented p).choose
  let g := (i.represented p).choose_spec.choose
  right π g (i.inc r) (i.di r (i.lift hs r b))

theorem transport_eq (hs : i.split) (r : R) (g : H.carrier) (b : S.model) :
    i.transport hs (π.act (i.inc r,g)) b =
      right π g (i.inc r) (i.di r (i.lift hs r b)) :=
  i.independent hs _ r _ g (i.represented _).choose_spec.choose_spec b

theorem transport_inc (hs : i.split) (r : R) (b : S.model) :
    i.transport hs (i.inc r) b = i.di r (i.lift hs r b) := by
  have e := i.transport_eq hs r 1 b
  rw [π.rightOne,right_one] at e
  exact e

theorem transport_invariant (hs : i.split) (g : H.carrier) (p : P.carrier) (b : S.model) :
    right π g p (i.transport hs p b) = i.transport hs (π.act (p,g)) b := by
  obtain ⟨r,h,rfl⟩ := i.represented p
  rw [i.transport_eq,right_mul,π.rightMul,i.transport_eq]

theorem transport_base (hs : i.split) (p : P.carrier) (b : S.model) :
    base π p (i.transport hs p b) = b := by
  obtain ⟨r,h,rfl⟩ := i.represented p
  rw [i.transport_eq,base_right,i.base_di,i.base_lift]

/-- Complex linearity is inherited from the intersection construction
since right translations are holomorphic. -/
def globalLift (hs : i.split) (p : P.carrier) : S.model →L[ℂ] P.model :=
  LinearMap.toContinuousLinearMap
    { toFun := i.transport hs p
      map_add' := by
        intro b c
        obtain ⟨r,h,rfl⟩ := i.represented p
        simp only [i.transport_eq,i.lift_add,map_add]
      map_smul' := by
        intro a b
        obtain ⟨r,h,rfl⟩ := i.represented p
        simp only [RingHom.id_apply,i.transport_eq,i.lift_complex_smul,map_smul] }

def reducedLift (hs : i.split) (r : R) : S.model →L[ℝ] D :=
  LinearMap.toContinuousLinearMap
    { toFun := i.lift hs r
      map_add' := i.lift_add hs r
      map_smul' := i.lift_smul hs r }

end WeakReduction

end ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
end
