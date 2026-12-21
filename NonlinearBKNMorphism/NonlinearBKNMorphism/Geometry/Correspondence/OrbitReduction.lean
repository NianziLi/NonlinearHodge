import NonlinearBKNMorphism.Geometry.HarmonicMetric.HarmonicReduction
import NonlinearBKNMorphism.Geometry.Coupling.AssociatedComoment

/-!
# A harmonic orbit map as a reduction of the principal suspension

We use the principal quotient and the subset cut out by the orbit map
from the first paper's `HarmonicReduction`. In the left-action convention
of `Associated.Reduction`, a change of frame acts by inverse right
translation. The associated space is canonically the original diagonal
suspension, independently of any frame chosen on the base.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.OrbitReduction

open NonlinearHodge.PaperGeometry.HarmonicReduction
open NonlinearBKNMorphism.Coupling.Associated

variable {Γ G E S M Y : Type*} [Group Γ] [Group G] [MulAction Γ E] [MulAction G M]
    (ρ : Γ →* G)

/-- The principal flat suspension before compact reduction. -/
def Principal (ρ : Γ →* G) (E : Type*) [MulAction Γ E] :=
  @NonlinearHodge.PaperGeometry.Suspension.Total Γ E G _ _ (MulAction.compHom G ρ)

def frame (x : E) (g : G) : Principal ρ E := Quotient.mk _ (x,g)

theorem frame_change (γ : Γ) (x : E) (g : G) :
    frame ρ (γ • x) (ρ γ * g) = frame ρ x g :=
  Quotient.sound ⟨γ,rfl⟩

def translateBy (a : G) (z : Principal ρ E) : Principal ρ E :=
  Quotient.liftOn z (fun p : E × G => frame ρ p.1 (p.2 * a⁻¹)) (by
    rintro _ ⟨x,g⟩ ⟨γ,rfl⟩
    change frame ρ (γ • x) (ρ γ * g * a⁻¹) = _
    rw [mul_assoc,frame_change])

instance principalAction : MulAction G (Principal ρ E) where
  smul := translateBy ρ
  one_smul z := by
    refine Quotient.inductionOn z ?_
    rintro ⟨x,g⟩
    change frame ρ x (g * 1⁻¹) = frame ρ x g
    rw [inv_one,mul_one]
  mul_smul a b z := by
    refine Quotient.inductionOn z ?_
    rintro ⟨x,g⟩
    change frame ρ x (g * (a * b)⁻¹) = frame ρ x (g * b⁻¹ * a⁻¹)
    rw [mul_inv_rev,mul_assoc]

theorem frame_smul (a : G) (x : E) (g : G) :
    a • frame ρ x g = frame ρ x (g * a⁻¹) := rfl

variable (ω : M)
local notation "K" => MulAction.stabilizer G ω
variable (H : E → G ⧸ MulAction.stabilizer G ω) (hH : ∀ γ : Γ, ∀ x : E, H (γ • x) = ρ γ • H x)

def domain : Set (Principal ρ E) := reductionOfCosetMap ρ ω H hH

/-- The actual reduction of the principal suspension cut out by the
equivariant coset map. -/
def Reduced :=
  {z : Principal ρ E // z ∈ domain ρ ω H hH}


theorem reduced_smul (k : K) {z : Principal ρ E}
    (hz : z ∈ domain ρ ω H hH) :
    k.val • z ∈ domain ρ ω H hH := by
  revert hz
  refine Quotient.inductionOn z ?_
  rintro ⟨x,g⟩ hg
  change (g * k.val⁻¹) • ω = family ω H x
  change g • ω = family ω H x at hg
  rw [mul_smul,show k.val⁻¹ • ω = ω from (k⁻¹).property,hg]

instance reducedAction : MulAction K (Reduced ρ ω H hH) where
  smul k z := ⟨k.val • z.val,reduced_smul ρ ω H hH k z.property⟩
  one_smul z := Subtype.ext (one_smul G (z.val : Principal ρ E))
  mul_smul a b z := Subtype.ext (mul_smul a.val b.val (z.val : Principal ρ E))

variable (p : E → S) (inv : ∀ γ : Γ, ∀ x : E, p (γ • x) = p x)
    (onto : Function.Surjective p)
    (orbit : ∀ x y, p x = p y → ∃ γ : Γ, γ • x = y)
    (free : ∀ (γ : Γ) (x : E), γ • x = x → γ = 1)

def project (inv : ∀ γ : Γ, ∀ x : E, p (γ • x) = p x) : Principal ρ E → S :=
  Quotient.lift (fun z : E × G => p z.1) (by
    rintro _ ⟨x,g⟩ ⟨γ,rfl⟩
    exact inv γ x)

include free in
theorem frame_injective (x : E) : Function.Injective (frame ρ x) := by
  intro g g' h
  obtain ⟨γ,hγ⟩ := Quotient.exact h
  change (γ • x,ρ γ * g') = (x,g) at hγ
  have he := free γ x (congrArg Prod.fst hγ)
  change γ = 1 at he
  have hp : ρ γ * g' = g := congrArg Prod.snd hγ
  rw [he,map_one,one_mul] at hp
  exact hp.symm

include orbit in
theorem frame_over (x : E) (z : Principal ρ E) (hz : project ρ p inv z = p x) :
    ∃ g, frame ρ x g = z := by
  revert hz
  refine Quotient.inductionOn z ?_
  rintro ⟨y,g⟩ hy
  obtain ⟨γ,rfl⟩ := orbit y x hy
  exact ⟨_,frame_change ρ γ y g⟩

variable (Y) [MulAction G Y]

/-- The two torsors attached to the orbit map, with the principal
action and compact subgroup acting on the same model fiber. -/
def reduction (onto : Function.Surjective p)
    (orbit : ∀ x y, p x = p y → ∃ γ : Γ, γ • x = y)
    (free : ∀ (γ : Γ) (x : E), γ • x = x → γ = 1) :
    Reduction K G (Reduced ρ ω H hH) (Principal ρ E) Y S where
  ι := (K).subtype
  embed z := z.val
  intertwine _ _ := rfl
  restricts _ _ := rfl
  π := project ρ p inv
  invariant a z := by
    refine Quotient.inductionOn z ?_
    intro v
    rfl
  cover := by
    intro s
    obtain ⟨x,rfl⟩ := onto s
    obtain ⟨u,hu,_⟩ := coset_reduction_over_lift ρ ω H hH x
    exact ⟨⟨frame ρ x u.val,hu⟩,rfl⟩
  small := by
    rintro ⟨z,hz⟩ ⟨w,hw⟩ e
    change project ρ p inv z = project ρ p inv w at e
    suffices ∃ k : K, k.val • z = w by
      obtain ⟨k,hk⟩ := this
      exact ⟨k,Subtype.ext hk⟩
    revert hz e
    refine Quotient.inductionOn z ?_
    rintro ⟨x,g⟩ hg e
    obtain ⟨g',rfl⟩ := frame_over ρ p inv orbit x w e.symm
    obtain ⟨k,hk,_⟩ := existsUnique_translation ω (x := x) (h := family ω H)
      (⟨g,hg⟩ : Frame (G := G) ω (family ω H) x) ⟨g',hw⟩
    refine ⟨k⁻¹,?_⟩
    change frame ρ x (g * (k.val⁻¹)⁻¹) = _
    rw [inv_inv]
    exact congrArg (frame ρ x) (congrArg Subtype.val hk)
  large := by
    intro z w
    refine Quotient.inductionOn z ?_
    rintro ⟨x,g⟩ e
    obtain ⟨g',rfl⟩ := frame_over ρ p inv orbit x w e.symm
    refine ⟨g'⁻¹ * g,?_⟩
    change frame ρ x (g * (g'⁻¹ * g)⁻¹) = _
    rw [mul_inv_rev,inv_inv,mul_inv_cancel_left]
  free z := by
    refine Quotient.inductionOn z ?_
    rintro ⟨x,g⟩ a b h
    have he : g * a⁻¹ = g * b⁻¹ := frame_injective ρ free x h
    exact inv_injective (mul_left_cancel he)


variable {Y}

/-- A point of the associated space calculated in the frame of a lift. -/
def associate (x : E) (y : Y) : Total G (Principal ρ E) Y :=
  point G (frame ρ x 1) y

theorem associate_in_frame (x : E) (g : G) (y : Y) :
    associate ρ x (g • y) = point G (frame ρ x g) y := by
  have e := point_smul g (frame ρ x g) y
  rw [frame_smul,mul_inv_cancel] at e
  exact e

theorem associate_over (γ : Γ) (x : E) (y : Y) :
    associate ρ (γ • x) (ρ γ • y) = associate ρ x y := by
  rw [associate_in_frame]
  have h := frame_change ρ γ x 1
  rw [mul_one] at h
  rw [h]
  rfl

theorem associate_exact {x x' : E} {y y' : Y}
    (h : associate ρ x y = associate ρ x' y') : ∃ γ : Γ, γ • x = x' ∧ ρ γ • y = y' := by
  obtain ⟨g,hg⟩ := Quotient.exact h.symm
  change (g • frame ρ x 1, g • y) = (frame ρ x' 1,y') at hg
  have e : frame ρ x' 1 = frame ρ x g⁻¹ := by
    have k : g • frame ρ x 1 = frame ρ x' 1 := congrArg Prod.fst hg
    rw [frame_smul,one_mul] at k
    exact k.symm
  obtain ⟨γ,hγ⟩ := Quotient.exact e
  change (γ • x,ρ γ * g⁻¹) = (x',1) at hγ
  have he := mul_inv_eq_one.mp (show ρ γ * g⁻¹ = 1 from congrArg Prod.snd hγ)
  exact ⟨γ,congrArg Prod.fst hγ,he.symm ▸ (show g • y = y' from congrArg Prod.snd hg)⟩

theorem associate_onto (z : Total G (Principal ρ E) Y) :
    ∃ x y, associate ρ x y = z := by
  refine Quotient.inductionOn z ?_
  rintro ⟨q,y⟩
  refine Quotient.inductionOn q ?_
  rintro ⟨x,g⟩
  exact ⟨x,g • y,associate_in_frame ρ x g y⟩

/-- The associated bundle of the principal suspension identifies
with any presentation of the monodromy quotient by orbit classes. -/
def identify {X : Type*} (pack : E → Y → X)
    (surj : ∀ z, ∃ x y, pack x y = z)
    (classes : ∀ x y x' y', pack x y = pack x' y' ↔
      ∃ γ : Γ, γ • x = x' ∧ ρ γ • y = y') : X ≃ Total G (Principal ρ E) Y :=
  Equiv.ofBijective
    (fun z => associate ρ (surj z).choose (surj z).choose_spec.choose)
    (by
      have eq (x : E) (y : Y) :
          associate ρ (surj (pack x y)).choose (surj (pack x y)).choose_spec.choose =
            associate ρ x y := by
        obtain ⟨γ,hγ,hy⟩ := (classes _ _ _ _).mp (surj (pack x y)).choose_spec.choose_spec
        exact (associate_over ρ γ _ _).symm.trans (congrArg₂ (associate ρ) hγ hy)
      constructor
      · intro z w h
        exact (surj z).choose_spec.choose_spec.symm.trans
          (((classes _ _ _ _).mpr (associate_exact ρ h)).trans (surj w).choose_spec.choose_spec)
      · intro z
        obtain ⟨x,y,rfl⟩ := associate_onto ρ z
        exact ⟨pack x y,eq x y⟩)

theorem identify_apply {X : Type*} (pack : E → Y → X)
    (surj : ∀ z, ∃ x y, pack x y = z)
    (classes : ∀ x y x' y', pack x y = pack x' y' ↔
      ∃ γ : Γ, γ • x = x' ∧ ρ γ • y = y') (x : E) (y : Y) :
    identify ρ pack surj classes (pack x y) = associate ρ x y := by
  obtain ⟨γ,hγ,hy⟩ := (classes _ _ _ _).mp (surj (pack x y)).choose_spec.choose_spec
  exact (associate_over ρ γ _ _).symm.trans (congrArg₂ (associate ρ) hγ hy)

end NonlinearBKNMorphism.Graphs.Suspension.OrbitReduction

