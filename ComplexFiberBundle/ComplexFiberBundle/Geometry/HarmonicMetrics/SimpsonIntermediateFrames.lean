import ComplexFiberBundle.Geometry.HarmonicMetrics.SimpsonFromFiniteCovers

/-! # Common principal charts on the actual finite cover -/

noncomputable section
set_option quotPrecheck false

open CategoryTheory Filter Set Topology
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.AdmissiblePresentations

universe u
variable {Γ E : Type u} [Group Γ] [MulAction Γ E] [TopologicalSpace E]
  [ContinuousConstSMul Γ E] (R : Groups Γ)
variable {S : ComplexManifold.{u}} {p : E → S.carrier} (cover : IsCoveringMap p)
  (inv : ∀ (g : Γ) (e : E), p (g • e) = p e)
  (free : ∀ (e : E) (g h : Γ), g • e = h • e → g = h)
  (onto : Function.Surjective p) (transitive : ∀ a b : E, p a = p b → ∃ g : Γ, g • a = b)
  [∀ A : Object R, Nonempty A.fiber.carrier]
variable (obj : Object R → HiggsMorphisms.Object S)
  (identify : ∀ A : Object R, Suspended R E A ≃ₜ (obj A).total.carrier)
  (over : ∀ (A : Object R) (e : E) (y : A.fiber.carrier),
    (obj A).projection (identify A (Quotient.mk _ (e,y))) = p e)

local notation "J(" X ")" => 𝓘(ℂ, ComplexManifold.model X)
local instance (A : Object R) : MulAction Γ A.fiber.carrier := deckAction R A
variable (H : Subgroup Γ) [H.FiniteIndex]
local notation "D(" A ")" => onIntermediateCover R cover inv free onto transitive obj identify over H A

/-- Actual associated-bundle coordinates, obtained by extending a principal
frame on the intermediate cover through a homomorphism of structure groups. -/
def intermediateChart {L : Type u} [Group L] (A : Object R) (q : L →* R.G A.i)
    {U : Type u} (lift : U → E) (gauge : U → L) (z : U × A.fiber.carrier) :
    (D(A)).total.carrier :=
  (Quotient.mk _ (lift z.1,q (gauge z.1) • z.2) :
    Suspension.Total H E A.fiber.carrier)

variable {A B : Object R} (f : A ⟶ B)

local notation "mapH" => (show (D(A)).total.carrier → (D(B)).total.carrier from
  Suspension.mapFiber (Γ := H) (E := E) f.map (fun h => equivariant_monodromy R f.admissible h.val))

/-- In local frames obtained from one harmonic reduction, the pullback
fields are evaluations of the same principal Lie-algebra coefficient.
Holomorphicity and naturality of the arrow are conclusions. -/
structure IntermediatePrincipalFrameAt (x : (D(A)).total.carrier) where
  L : Type u
  [group : Group L]
  p₁ : L →* R.G A.i
  p₂ : L →* R.G B.i
  equivariant (h y) : f.map (p₁ h • y) = p₂ h • f.map y
  patch : ComplexManifold.{u}
  s : patch.carrier
  y : A.fiber.carrier
  lift : patch.carrier → E
  gauge : patch.carrier → L
  sourceValue : intermediateChart R cover inv free onto transitive obj identify over H A p₁ lift gauge (s,y) = x
  sourceHol : MDifferentiableAt (J(patch).prod J(A.fiber)) J((D(A)).total)
    (intermediateChart R cover inv free onto transitive obj identify over H A p₁ lift gauge) (s,y)
  targetHol : MDifferentiableAt (J(patch).prod J(B.fiber)) J((D(B)).total)
    (intermediateChart R cover inv free onto transitive obj identify over H B p₂ lift gauge) (s,f.map y)
  inverseChart : (D(A)).total.carrier → patch.carrier × A.fiber.carrier
  inverseValue : inverseChart x = (s,y)
  inverseHol : MDifferentiableAt J((D(A)).total) (J(patch).prod J(A.fiber)) inverseChart x
  inverseRight : intermediateChart R cover inv free onto transitive obj identify over H A p₁ lift gauge
    ∘ inverseChart =ᶠ[𝓝 x] id
  parameters : ComplexManifold.{u}
  origin : parameters.carrier
  groupChart : parameters.carrier → L
  atIdentity : groupChart origin = 1
  orbitHol : MDifferentiableAt J(parameters) J(A.fiber)
    (fun z => p₁ (groupChart z) • y) origin
  principalField : (Suspension.subgroupBaseManifold cover inv free H onto transitive).model → parameters.model
  sourceField (b) : (D(A)).theta x b = mfderiv J(parameters) J((D(A)).total)
    (fun z => intermediateChart R cover inv free onto transitive obj identify over H A p₁ lift gauge
      (s,p₁ (groupChart z) • y)) origin (principalField b)
  targetField (b) : (D(B)).theta
    (intermediateChart R cover inv free onto transitive obj identify over H B p₂ lift gauge (s,f.map y))
      b = mfderiv J(parameters) J((D(B)).total)
    (fun z => intermediateChart R cover inv free onto transitive obj identify over H B p₂ lift gauge
      (s,p₂ (groupChart z) • f.map y)) origin (principalField b)

attribute [instance] IntermediatePrincipalFrameAt.group

variable {R cover inv free onto transitive obj identify over H f}

variable {x : (onIntermediateCover R cover inv free onto transitive obj identify over H A).total.carrier}
  (c : IntermediatePrincipalFrameAt R cover inv free onto transitive obj identify over H f x)

theorem IntermediatePrincipalFrameAt.square (z : c.patch.carrier × A.fiber.carrier) :
    mapH ((intermediateChart R cover inv free onto transitive obj identify over H A c.p₁ c.lift c.gauge) z) = (intermediateChart R cover inv free onto transitive obj identify over H B c.p₂ c.lift c.gauge) (z.1,f.map z.2) := by
  change (Quotient.mk _ (c.lift z.1, f.map (c.p₁ (c.gauge z.1) • z.2)) :
    Suspension.Total H E B.fiber.carrier) = _
  rw [c.equivariant]
  rfl

include c in
theorem IntermediatePrincipalFrameAt.holomorphicAt : MDifferentiableAt J((D(A)).total) J((D(B)).total) mapH x := by
  let m (z : c.patch.carrier × A.fiber.carrier) := (z.1,f.map z.2)
  have hm : MDifferentiableAt (J(c.patch).prod J(A.fiber)) (J(c.patch).prod J(B.fiber))
      m (c.s,c.y) :=
    mdifferentiableAt_fst.prodMk ((f.map.holomorphic _).comp _ mdifferentiableAt_snd)
  have h := (c.targetHol.comp (c.s,c.y) hm).comp_of_eq x c.inverseHol c.inverseValue
  apply h.congr_of_eventuallyEq
  filter_upwards [c.inverseRight] with z hz
  exact (congrArg mapH hz).symm.trans (c.square (c.inverseChart z))

include c in
theorem IntermediatePrincipalFrameAt.intertwines (b : (Suspension.subgroupBaseManifold cover inv free H onto transitive).model) :
    mfderiv J((D(A)).total) J((D(B)).total) mapH x ((D(A)).theta x b) =
      (D(B)).theta (mapH x) b := by
  let a := fun z => (intermediateChart R cover inv free onto transitive obj identify over H A c.p₁ c.lift c.gauge) (c.s,c.p₁ (c.groupChart z) • c.y)
  let d := fun z => (intermediateChart R cover inv free onto transitive obj identify over H B c.p₂ c.lift c.gauge) (c.s,c.p₂ (c.groupChart z) • f.map c.y)
  have hx : a c.origin = x := by simpa [a,c.atIdentity] using c.sourceValue
  have ha : MDifferentiableAt J(c.parameters) J((D(A)).total) a c.origin := by
    apply c.sourceHol.comp_of_eq _ (mdifferentiableAt_const.prodMk c.orbitHol)
    simp [c.atIdentity]
  have eq : mapH ∘ a = d := funext fun z => (c.square _).trans
    (congrArg (fun y => (intermediateChart R cover inv free onto transitive obj identify over H B c.p₂ c.lift c.gauge) (c.s,y)) (c.equivariant (c.groupChart z) c.y))
  have value := c.square (c.s,c.y)
  rw [c.sourceValue] at value
  erw [value,c.targetField,c.sourceField]
  exact (mfderiv_comp_apply_of_eq c.origin c.holomorphicAt ha hx (c.principalField b)).symm.trans
    (congrArg (fun w => mfderiv J(c.parameters) J((D(B)).total) w c.origin (c.principalField b)) eq)


/-- The analytic input on the finite cover can be supplied by local
principal frames. The resulting Higgs morphism is the original arrow. -/
theorem commonHarmonicComparison_of_frames
    (frames : ∀ x, Nonempty (IntermediatePrincipalFrameAt R cover inv free onto transitive
      obj identify over H f x)) :
    CommonHarmonicComparison R cover inv free onto transitive obj identify over f := by
  let F' : HiggsMorphisms.Hom (D(A)) (D(B)) :=
    { map := ⟨mapH,fun x => (frames x).some.holomorphicAt⟩
      over := by
        intro z
        induction z using Quotient.inductionOn with
        | _ v => rfl
      intertwines := fun x b => (frames x).some.intertwines b }
  exact ⟨H,inferInstance,F',fun _ => rfl⟩


variable (frames : ∀ {A B : Object R} (f : A ⟶ B),
  ∃ (K : Subgroup Γ) (fin : K.FiniteIndex), letI := fin
    ∀ x, Nonempty (IntermediatePrincipalFrameAt R cover inv free onto transitive
      obj identify over K f x))

include frames in
private theorem comparisonsFromFrames {A B : Object R} (f : A ⟶ B) :
    CommonHarmonicComparison R cover inv free onto transitive obj identify over f := by
  obtain ⟨K,fin,h⟩ := frames f
  letI := fin
  exact commonHarmonicComparison_of_frames (H := K) h

/-- The faithful functor of Proposition 5.22, with the local principal
frames of a common harmonic reduction as its analytic input. -/
abbrev simpsonFromIntermediateFrames : Object R ⥤ HiggsMorphisms.Object S :=
  simpsonFromFiniteCovers R cover inv free onto transitive obj identify over
    (fun f => comparisonsFromFrames frames f)

theorem simpsonFromIntermediateFrames_faithful (e : E) :
    (simpsonFromIntermediateFrames (R := R) (cover := cover) (inv := inv)
      (free := free) (onto := onto) (transitive := transitive) (obj := obj)
      (identify := identify) (over := over) @frames).Faithful :=
  simpsonFromFiniteCovers_faithful R cover inv free onto transitive obj identify over
    (fun f => comparisonsFromFrames frames f) e

end NonlinearHodge.PaperGeometry.AdmissiblePresentations
