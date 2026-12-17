import ComplexFiberBundle.Geometry.FlatBundles.MonodromyAssociatedBundle
import ComplexFiberBundle.Geometry.HiggsBundles.NormalizedBinarySquare
import ComplexFiberBundle.Geometry.HiggsBundles.VeroneseReductivity
import ComplexFiberBundle.Geometry.HiggsBundles.GLStandardBundle

noncomputable section
open Module CategoryTheory
open scoped Manifold
open NzLean.NonlinearHarmonicMetrics.Definition520
namespace ComplexFiberBundle.Geometry.HiggsBundles.Veronese
variable {m d : ℕ} {B : KahlerBase.{0}}

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

/-- The associated symmetric-power representation in the multiset basis. -/
abbrev symRep (ρ : B.PiOne →* LinearUnits m) (d : ℕ) :=
  (symmetricGL m d).comp ρ

theorem symRep_reductive (ρ : B.PiOne →* LinearUnits m)
    (hr : TrivialUnipotentRadical (zarClosure (Set.range ρ))) (hd : 0 < d) :
    TrivialUnipotentRadical (zarClosure (Set.range (symRep ρ d))) :=
  reductive_image hd (symmetricGL m d) (symmetricGL_regular m d)
    spectrum_of_unipotent_image ρ hr

/-- The matrix of the induced action on mixed symmetric tensors. -/
theorem symRep_tprod (ρ : B.PiOne →* LinearUnits m) (γ : B.PiOne)
    (x : Fin d → Vec m) :
    (symRep ρ d γ).val (coords m d (SymmetricPower.tprod ℂ x)) =
      coords m d (SymmetricPower.tprod ℂ (fun i => (ρ γ).val (x i))) := by
  change (symmetricGL m d (ρ γ)).val _ = _
  rw [symmetricGL_apply,LinearEquiv.symm_apply_apply,diagonal_tprod]

def projection₂ (m d : ℕ) : (standardGL m).Points →* (standardGL (size m d)).Points where
  toFun g := ⟨symmetricGL m d g.val,Subgroup.mem_top _⟩
  map_one' := Subtype.ext (symmetricGL m d).map_one
  map_mul' g h := Subtype.ext ((symmetricGL m d).map_mul g.val h.val)

theorem projection₂_regular (m d : ℕ) :
    (standardGL m).Algebraic (standardGL (size m d)) (projection₂ m d) := by
  intro i
  obtain ⟨P,hP⟩ := symmetricGL_regular m d i
  exact ⟨P,fun g => hP g.val⟩

variable (ρ : B.PiOne →* LinearUnits m)
  (hr : TrivialUnipotentRadical (zarClosure (Set.range ρ)))

def induced (d : ℕ) (hd : 0 < d) :
    FlatMorphism (linearBundle ρ hr) (linearBundle (symRep ρ d) (symRep_reductive ρ hr hd)) where
  ψ := ⟨veronese m d, mdifferentiable_iff_differentiable.mpr (veronese_holomorphic m d)⟩
  equivariant γ v := veronese_equivariant (ρ γ) v

/-- The specific auxiliary data in Example 5.24. The identity, the
symmetric-power map and their common source are fixed in the statement. -/
def StandardData (hd : 0 < d) : Prop :=
  let X := linearBundle ρ hr
  let Y := linearBundle (symRep ρ d) (symRep_reductive ρ hr hd)
  let p₁ := MonoidHom.id (standardGL m).Points
  let p₂ := projection₂ m d
  (standardGL m).ReductiveRep (fullRep ρ) ∧
    (standardGL m).Algebraic X.G p₁ ∧ (standardGL m).Algebraic Y.G p₂ ∧
    p₁.comp (fullRep ρ) = X.ρ ∧ p₂.comp (fullRep ρ) = Y.ρ ∧
    ∀ (g : (standardGL m).Points) (v : Vec m),
      (induced ρ hr d hd).ψ (X.act (p₁ g) v) = Y.act (p₂ g) ((induced ρ hr d hd).ψ v)

theorem standard_data (hd : 0 < d) : StandardData ρ hr hd := by
  refine ⟨hr,?_,projection₂_regular m d,rfl,rfl,?_⟩
  · intro i
    exact ⟨MvPolynomial.X i,fun g => (MvPolynomial.eval_X i).symm⟩
  · intro g v
    exact veronese_equivariant g.val v

theorem induced_admissible (hd : 0 < d) : IsAdmissible (induced ρ hr d hd) :=
  ⟨standardGL m,fullRep ρ,MonoidHom.id _,projection₂ m d,standard_data ρ hr hd⟩

/-- Every lift of a base point gives genuine vector-space coordinates
on its entire suspension fiber. -/
private theorem deck_free (s : B.Cover) (γ : B.PiOne) (h : B.deck γ s = s) : γ = 1 := by
  have h' : γ.asIso.inv ≫ s.2 = s.2 := by
    change (⟨s.1,γ.asIso.inv ≫ s.2⟩ : B.Cover) = s at h
    exact eq_of_heq (Sigma.mk.inj h).2
  apply Aut.ext
  apply Iso.ext_inv
  rw [← cancel_mono s.2]
  exact h'.trans (Category.id_comp _).symm

private theorem deck_mul (s : B.Cover) (γ δ : B.PiOne) :
    B.deck (γ * δ) s = B.deck γ (B.deck δ s) := by
  change (⟨s.1,(γ.asIso.inv ≫ δ.asIso.inv) ≫ s.2⟩ : B.Cover) =
    (⟨s.1,γ.asIso.inv ≫ δ.asIso.inv ≫ s.2⟩ : B.Cover)
  rw [Category.assoc]

private theorem deck_one (s : B.Cover) : B.deck 1 s = s := by
  change (⟨s.1,𝟙 _ ≫ s.2⟩ : B.Cover) = s
  rw [Category.id_comp]

private theorem move_between (p q : B.Cover) (h : p.1 = q.1) :
    ∃ γ : B.PiOne, B.deck γ p = q := by
  obtain ⟨a,p⟩ := p
  obtain ⟨b,q⟩ := q
  change a = b at h
  subst b
  refine ⟨Aut.of ((asIso p).trans (asIso q).symm),?_⟩
  change (⟨a,(q ≫ inv p) ≫ p⟩ : B.Cover) = ⟨a,q⟩
  rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]

private def movePoint (γ : B.PiOne) (p : B.Cover × Vec m) : B.Cover × Vec m :=
  (B.deck γ p.1,(ρ γ).val p.2)

private theorem move_one (p : B.Cover × Vec m) : movePoint ρ 1 p = p := by
  rw [movePoint,deck_one,map_one]
  rfl

private theorem move_mul (γ δ : B.PiOne) (p : B.Cover × Vec m) :
    movePoint ρ (γ * δ) p = movePoint ρ γ (movePoint ρ δ p) := by
  rw [movePoint,deck_mul,map_mul]
  rfl

private theorem from_quotient {p q : B.Cover × Vec m}
    (h : Relation.EqvGen (linearBundle ρ hr).diagonal p q) :
    ∃ γ : B.PiOne, q = movePoint ρ γ p := by
  induction h with
  | rel x y h => exact h
  | refl x => exact ⟨1,(move_one ρ x).symm⟩
  | symm x y _ ih =>
    obtain ⟨γ,rfl⟩ := ih
    exact ⟨γ⁻¹,by rw [← move_mul,inv_mul_cancel,move_one]⟩
  | trans x y z _ _ i j =>
    obtain ⟨γ,rfl⟩ := i
    obtain ⟨δ,rfl⟩ := j
    exact ⟨δ * γ,(move_mul ρ δ γ x).symm⟩

theorem bracket_injective (s : B.Cover) : Function.Injective ((linearBundle ρ hr).bracket s) := by
  intro v w h
  obtain ⟨γ,hγ⟩ := from_quotient ρ hr (Quot.eq.mp h)
  have he : s = B.deck γ s := congrArg Prod.fst hγ
  have hw : w = (ρ γ).val v := congrArg Prod.snd hγ
  rw [deck_free s γ he.symm,map_one] at hw
  exact hw.symm

theorem fiberCoordinates (s : B.Cover) (x : (linearBundle ρ hr).Total)
    (hx : (linearBundle ρ hr).projection x = s.1) :
    ∃! v : Vec m, (linearBundle ρ hr).bracket s v = x := by
  induction x using Quot.inductionOn with
  | _ p =>
    obtain ⟨γ,hγ⟩ := move_between p.1 s hx
    have he : (linearBundle ρ hr).bracket s ((ρ γ).val p.2) =
        Quot.mk (linearBundle ρ hr).diagonal p :=
      (Quot.sound (show (linearBundle ρ hr).diagonal p (s,(ρ γ).val p.2) from
        ⟨γ,Prod.ext hγ.symm rfl⟩)).symm
    exact ⟨_,he,fun v hv => bracket_injective ρ hr s (hv.trans he.symm)⟩


open ComplexFiberBundle.Geometry.FlatBundles

def stdCoords : LinearTaylor.StandardGL (linearBundle ρ hr) where
  full := rfl
  basis := Equiv.refl (Vec m)
  hol := mdifferentiable_id
  inverse := mdifferentiable_id
  action _ _ := rfl

theorem all_admissible {n : ℕ} (σ : B.PiOne →* LinearUnits n)
    (hs : TrivialUnipotentRadical (zarClosure (Set.range σ)))
    (F : FlatMorphism (linearBundle ρ hr) (linearBundle σ hs)) : IsAdmissible F :=
  JointAuxiliary.admissible_of_linear (stdCoords ρ hr).coordinates (stdCoords σ hs).coordinates F

/-- A complex-linear map on the entire fiber over the endpoint of s,
written in the vector coordinates given by this lift. -/
def LinearOnFiber {n : ℕ} (σ : B.PiOne →* LinearUnits n)
    (hs : TrivialUnipotentRadical (zarClosure (Set.range σ)))
    (F : FlatMorphism (linearBundle ρ hr) (linearBundle σ hs)) (s : B.Cover) : Prop :=
  ∃ A : Vec m →ₗ[ℂ] Vec n, ∀ v : Vec m,
    F.onTotal ((linearBundle ρ hr).bracket s v) = (linearBundle σ hs).bracket s (A v)

theorem degree_pos (hd : 2 ≤ d) : 0 < d := by omega

theorem not_linear_on_fiber (hm : 1 ≤ m) (hd : 2 ≤ d) (s : B.Cover) :
    ¬ LinearOnFiber ρ hr (symRep ρ d) (symRep_reductive ρ hr (degree_pos hd))
      (induced ρ hr d (degree_pos hd)) s := by
  rintro ⟨A,hA⟩
  apply veronese_nonlinear hm hd
  refine ⟨A,fun v => ?_⟩
  exact bracket_injective (symRep ρ d) (symRep_reductive ρ hr (degree_pos hd)) s (hA v).symm

theorem strict_inclusion (hm : 1 ≤ m) (hd : 2 ≤ d) :
    {F | ∀ s, LinearOnFiber ρ hr (symRep ρ d) (symRep_reductive ρ hr (degree_pos hd)) F s} ⊂
      {F | IsAdmissible F} := by
  refine ⟨fun F _ => all_admissible ρ hr _ _ F, ?_⟩
  intro h
  let s : B.Cover := ⟨B.s₀,𝟙 _⟩
  exact not_linear_on_fiber ρ hr hm hd s (h (show induced ρ hr d (degree_pos hd) ∈
    {F | IsAdmissible F} from induced_admissible ρ hr (degree_pos hd)) s)

/-- Li–Sheng, Example 5.24, in bases of V and its actual symmetric power.
As in Definition 5.20 the reductivity condition on both suspensions
is triviality of the unipotent radical of the monodromy closure.
The last formula uses the normalized basis of the binary square. -/
theorem veroneseMorphism (hm : 1 ≤ m) (hd : 2 ≤ d) :
    let hp := degree_pos hd
    let ht := symRep_reductive ρ hr hp
    let X := linearBundle ρ hr
    let Y := linearBundle (symRep ρ d) ht
    let F := induced ρ hr d hp
    finrank ℂ (Power m d) = (m + d - 1).choose d ∧
    TrivialUnipotentRadical (zarClosure (Set.range (symRep ρ d))) ∧
    (∀ γ (x : Fin d → Vec m),
      (symRep ρ d γ).val (coords m d (SymmetricPower.tprod ℂ x)) =
        coords m d (SymmetricPower.tprod ℂ (fun i => (ρ γ).val (x i)))) ∧
    Differentiable ℂ (veronese m d) ∧
    (∀ (g : LinearUnits m) v, veronese m d (g.val v) =
      (symmetricGL m d g).val (veronese m d v)) ∧
    (∀ (t : ℂ) v, veronese m d (t • v) = t ^ d • veronese m d v) ∧
    (∀ v, v ≠ 0 → veronese m d v ≠ 0) ∧
    StandardData ρ hr hp ∧ IsAdmissible F ∧
    (∀ s (v : Vec m), F.onTotal (X.bracket s v) =
      Y.bracket s (coords m d (SymmetricPower.tprod ℂ (fun _ : Fin d => v)))) ∧
    (∀ x, Y.projection (F.onTotal x) = X.projection x) ∧
    (∀ (s : B.Cover) x, X.projection x = s.1 → ∃! v : Vec m, X.bracket s v = x) ∧
    (∀ (s : B.Cover) y, Y.projection y = s.1 → ∃! w : Vec (size m d), Y.bracket s w = y) ∧
    (∀ s, ¬ LinearOnFiber ρ hr (symRep ρ d) ht F s) ∧
    ({f | ∀ s, LinearOnFiber ρ hr (symRep ρ d) ht f s} ⊂ {f | IsAdmissible f}) ∧
    (∀ v : Vec 2, binaryCoordinates ((coords 2 2).symm (veronese 2 2 v)) =
      ![(v 0)^2,(Real.sqrt 2 : ℂ) * v 0 * v 1,(v 1)^2]) := by
  intro hp ht X Y F
  refine ⟨symmetric_finrank m d,ht,symRep_tprod ρ,veronese_holomorphic m d,
    veronese_equivariant,veronese_smul,fun _ hv => veronese_ne_zero hv,
    standard_data ρ hr hp,induced_admissible ρ hr hp,fun _ _ => rfl,
    F.overBase,fiberCoordinates ρ hr,fiberCoordinates (symRep ρ d) ht,
    not_linear_on_fiber ρ hr hm hd,strict_inclusion ρ hr hm hd,?_⟩
  intro v
  rw [veronese,LinearEquiv.symm_apply_apply,binary_formula]

end ComplexFiberBundle.Geometry.HiggsBundles.Veronese
end
