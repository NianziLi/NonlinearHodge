import ComplexFiberBundle.Cohomology.KodairaSpencer.SplittingCochains

/-!
# The degree-zero connecting homomorphism

For the tangent sequence in §3.1, one first applies Hom(f*TS, –), so the
identity of f*TS becomes a closed section of the quotient. The connecting
class of the identity is computed by differentiating any lift. The lift may
be a family of local holomorphic splittings, or the restriction of a global
smooth splitting. This file proves the connecting construction in the same
degree-one quotient module as `Extension.extension_eq_curvature`.

`Segment` records only the exactness and commutation laws in the small
range of degrees needed by the construction. Applying it to analytic sheaf
cohomology also requires a compatible resolution/comparison.
-/

namespace NonlinearHodge.PaperGeometry.ConnectingClass

open Extension

variable {R C00 C10 C01 C20 C11 C02 : Type*} [Ring R]
  [AddCommGroup C00] [Module R C00] [AddCommGroup C10] [Module R C10]
  [AddCommGroup C01] [Module R C01] [AddCommGroup C20] [Module R C20]
  [AddCommGroup C11] [Module R C11] [AddCommGroup C02] [Module R C02]
  (D : Bicomplex R C00 C10 C01 C20 C11 C02)

variable (B0 B1 B2 Q0 Q1 : Type*) [AddCommGroup B0] [Module R B0]
  [AddCommGroup B1] [Module R B1] [AddCommGroup B2] [Module R B2]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]

/-- The left complex is the total complex of `D`. The middle and right
complexes have terms `Bi` and `Qi`. Exactness is expressed elementwise so
that lifts may be supplied without a choice of linear splitting. -/
structure Segment where
  incl0 : C00 →ₗ[R] B0
  incl1 : (C10 × C01) →ₗ[R] B1
  incl2 : (C20 × C11 × C02) →ₗ[R] B2
  proj0 : B0 →ₗ[R] Q0
  proj1 : B1 →ₗ[R] Q1
  dB0 : B0 →ₗ[R] B1
  dB1 : B1 →ₗ[R] B2
  dQ0 : Q0 →ₗ[R] Q1
  incl0_commutes : ∀ x, incl1 (totalZero D x) = dB0 (incl0 x)
  incl1_commutes : ∀ x, incl2 (totalOne D x) = dB1 (incl1 x)
  proj0_commutes : ∀ b, proj1 (dB0 b) = dQ0 (proj0 b)
  consecutive : ∀ b, dB1 (dB0 b) = 0
  proj0_surjective : Function.Surjective proj0
  exact0 : ∀ b, proj0 b = 0 ↔ ∃ x, incl0 x = b
  exact1 : ∀ b, proj1 b = 0 ↔ ∃ x, incl1 x = b
  incl1_injective : Function.Injective incl1
  incl2_injective : Function.Injective incl2

variable {D B0 B1 B2 Q0 Q1}

namespace Segment

variable (E : Segment D B0 B1 B2 Q0 Q1)

/-- The middle cochain lifting `z`, together with the vertical cycle whose
inclusion is its differential. -/
structure Lift (z : LinearMap.ker E.dQ0) where
  middle : B0
  projects : E.proj0 middle = z.val
  cycle : LinearMap.ker (totalOne D)
  differential : E.incl1 cycle.val = E.dB0 middle

theorem lift_exists (z : LinearMap.ker E.dQ0) : Nonempty (E.Lift z) := by
  obtain ⟨b, hb⟩ := E.proj0_surjective z.val
  have hzero : E.proj1 (E.dB0 b) = 0 := by
    rw [E.proj0_commutes, hb]
    exact z.property
  obtain ⟨v, hv⟩ := (E.exact1 _).mp hzero
  have hclosed : totalOne D v = 0 := by
    apply E.incl2_injective
    rw [E.incl1_commutes, hv, E.consecutive, map_zero]
  exact ⟨⟨b, hb, ⟨v, hclosed⟩, hv⟩⟩

/-- Subtract two lifts of the same closed quotient section. Exactness gives
a vertical primitive, and the difference of the two cycles is its boundary. -/
theorem class_independent {z : LinearMap.ker E.dQ0} (s t : E.Lift z) :
    classOf D s.cycle = classOf D t.cycle := by
  have hzero : E.proj0 (t.middle - s.middle) = 0 := by
    rw [map_sub, t.projects, s.projects, sub_self]
  obtain ⟨x, hx⟩ := (E.exact0 _).mp hzero
  apply (class_eq_iff D _ _).mpr
  refine ⟨x, Subtype.ext ?_⟩
  change totalZero D x = t.cycle.val - s.cycle.val
  apply E.incl1_injective
  rw [E.incl0_commutes, hx, map_sub, map_sub,
    s.differential, t.differential]

private noncomputable def connectingValue (z : LinearMap.ker E.dQ0) : H1 D :=
  classOf D (Classical.choice (E.lift_exists z)).cycle

private theorem connectingValue_eq {z : LinearMap.ker E.dQ0} (s : E.Lift z) :
    E.connectingValue z = classOf D s.cycle :=
  E.class_independent _ _

/-- The connecting homomorphism H⁰(Q) → H¹(D), in nonnegative degrees. -/
noncomputable def connecting : LinearMap.ker E.dQ0 →ₗ[R] H1 D where
  toFun := E.connectingValue
  map_add' x y := by
    obtain ⟨s⟩ := E.lift_exists x
    obtain ⟨t⟩ := E.lift_exists y
    let u : E.Lift (x + y) :=
      ⟨s.middle + t.middle, by simp [s.projects, t.projects],
        s.cycle + t.cycle, by simp [s.differential, t.differential]⟩
    rw [E.connectingValue_eq u, E.connectingValue_eq s, E.connectingValue_eq t]
    exact map_add (LinearMap.range (boundary D)).mkQ s.cycle t.cycle
  map_smul' a x := by
    obtain ⟨s⟩ := E.lift_exists x
    let u : E.Lift (a • x) :=
      ⟨a • s.middle, by simp [s.projects],
        a • s.cycle, by simp [s.differential]⟩
    rw [E.connectingValue_eq u, E.connectingValue_eq s]
    exact map_smul (LinearMap.range (boundary D)).mkQ a s.cycle

/-- A class can be computed from *any* cochain lifting the given element.
In particular, for the closed identity section, these are local splittings
or a global connection with its local restrictions. -/
theorem connecting_eq_of_lift {z : LinearMap.ker E.dQ0} (s : E.Lift z) :
    E.connecting z = classOf D s.cycle :=
  E.connectingValue_eq s

/-- Exactness at H⁰(Q): the connecting class vanishes exactly when the
quotient section has a closed lift in the middle complex. -/
theorem connecting_eq_zero_iff (z : LinearMap.ker E.dQ0) :
    E.connecting z = 0 ↔ ∃ b, E.proj0 b = z.val ∧ E.dB0 b = 0 := by
  obtain ⟨s⟩ := E.lift_exists z
  constructor
  · intro hz
    have h : classOf D 0 = classOf D s.cycle := by
      rw [← E.connecting_eq_of_lift s, hz]
      exact map_zero (LinearMap.range (boundary D)).mkQ
    obtain ⟨a, ha⟩ := (class_eq_iff D _ _).mp h
    have hda : totalZero D a = s.cycle.val := by
      rw [sub_zero] at ha
      exact congrArg (fun v : LinearMap.ker (totalOne D) => v.val) ha
    refine ⟨s.middle - E.incl0 a, ?_, ?_⟩
    · rw [map_sub, s.projects, (E.exact0 _).mpr ⟨a, rfl⟩, sub_zero]
    · rw [map_sub, ← E.incl0_commutes, hda, s.differential, sub_self]
  · rintro ⟨b, hb, hdb⟩
    let s0 : E.Lift z := ⟨b, hb, 0, by simpa using hdb.symm⟩
    rw [E.connecting_eq_of_lift s0]
    exact map_zero (LinearMap.range (boundary D)).mkQ

end Segment
end NonlinearHodge.PaperGeometry.ConnectingClass

noncomputable section

namespace NonlinearHodge.PaperGeometry.IdentityBoundary

open Extension ConnectingClass SplittingCochains CoverDolbeault TopologicalSpace
open scoped Manifold

section Complex

variable {R C00 C10 C01 C20 C11 C02 : Type*} [CommRing R]
  [AddCommGroup C00] [Module R C00] [AddCommGroup C10] [Module R C10]
  [AddCommGroup C01] [Module R C01] [AddCommGroup C20] [Module R C20]
  [AddCommGroup C11] [Module R C11] [AddCommGroup C02] [Module R C02]
  (D : Bicomplex R C00 C10 C01 C20 C11 C02)
  (c : LinearMap.ker (totalOne D))

/-- Coordinates for the pullback along the map R[0] → Q taking 1 to the
closed identity. In positive degrees the pullback is just the kernel complex.
The geometric chart coordinates and the Čech differential formula justifying
this presentation for the tangent sequence are proved below. -/
def scalarSegment :
    Segment D (C00 × R) (C10 × C01) (C20 × C11 × C02) R (Fin 0 → R) where
  incl0 := LinearMap.inl R C00 R
  incl1 := LinearMap.id
  incl2 := LinearMap.id
  proj0 := LinearMap.snd R C00 R
  proj1 := 0
  dB0 := (totalZero D).comp (LinearMap.fst R C00 R) +
    (LinearMap.snd R C00 R).smulRight c.val
  dB1 := totalOne D
  dQ0 := 0
  incl0_commutes x := by simp
  incl1_commutes _ := rfl
  proj0_commutes _ := rfl
  consecutive := by
    rintro ⟨a, t⟩
    change totalOne D (totalZero D a + t • c.val) = 0
    rw [map_add, total_squared, map_smul, show totalOne D c.val = 0 from c.property,
      smul_zero, add_zero]
  proj0_surjective t := ⟨(0,t), rfl⟩
  exact0 := by
    rintro ⟨a, t⟩
    change t = 0 ↔ ∃ x, (x, 0) = (a, t)
    constructor
    · rintro rfl
      exact ⟨a, rfl⟩
    · rintro ⟨x, h⟩
      exact (congrArg Prod.snd h).symm
  exact1 b := ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩
  incl1_injective := fun _ _ h => h
  incl2_injective := fun _ _ h => h

def identityScalar : LinearMap.ker (scalarSegment D c).dQ0 := ⟨1, rfl⟩

theorem connecting_one :
    (scalarSegment D c).connecting (identityScalar D c) = classOf D c := by
  apply (scalarSegment D c).connecting_eq_of_lift
    (s := ⟨(0, 1), rfl, c, ?_⟩)
  change c.val = totalZero D 0 + (1 : R) • c.val
  simp


/-- In chart coordinates, the other lift (γ,1) has derivative (0,r) when
δγ = −c and ∂̄γ = r. This computation takes place before passing to H¹. -/
theorem connecting_one_from_smooth_lift (k : C10) (r : C01) (γ : C00)
    (hc hol glues closed) (hγ : D.delta0 γ = -k) (hr : D.dbar0 γ = r) :
    let z := cechRepresentative D k hc hol
    (scalarSegment D z).connecting (identityScalar D z) = dolbeaultClass D r glues closed := by
  let z := cechRepresentative D k hc hol
  let v := dolbeaultRepresentative D r glues closed
  apply (scalarSegment D z).connecting_eq_of_lift (s := ⟨(γ, 1), rfl, v, ?_⟩)
  change (0,r) = (D.delta0 γ, D.dbar0 γ) + (1 : R) • (k,0)
  rw [one_smul, hγ, hr]
  simp

/-- The connecting class of the lifted scalar identity with Čech derivative k. -/
def cechBoundary (k : C10) (hc : D.delta10 k = 0) (hol : D.dbar10 k = 0) : H1 D :=
  let z := cechRepresentative D k hc hol
  (scalarSegment D z).connecting (identityScalar D z)

theorem cechBoundary_eq (k : C10) (hc hol) :
    cechBoundary D k hc hol = cechClass D k hc hol :=
  connecting_one D (cechRepresentative D k hc hol)

theorem cechBoundary_eq_dolbeault (k : C10) (r : C01) (γ : C00)
    (hc hol glues closed) (hγ : D.delta0 γ = -k) (hr : D.dbar0 γ = r) :
    cechBoundary D k hc hol = dolbeaultClass D r glues closed :=
  connecting_one_from_smooth_lift D k r γ hc hol glues closed hγ hr

end Complex

section Tangent

set_option maxHeartbeats 700000

variable {X S E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {ι : Type*} {f : X → S}


variable {U : OpenCover X ι} {M H : Forms (Ambient (E := E) (B := B) f)}
variable (hHM : ∀ V : Opens X, H.regular V ≤ M.regular V) (σ : LocalSplittings (E := E) (B := B) (f := f) U H)


/-- Reconstruct a chartwise tangent-valued Hom section from its vertical
coordinate a and a scalar multiple t of the chart splitting. -/
def ambientLift (a : C0 (verticalForms (E := E) (B := B) (f := f) M) U) (t : ℂ) : C0 M U := fun i =>
  ⟨toAmbient (E := E) (B := B) (f := f) _ (a i).val + t • (fun x => (σ.lift i x).val),
   (M.regular _).add_mem (a i).property ((M.regular _).smul_mem t (hHM _ (σ.regular i)))⟩

theorem ambientLift_projects (a : C0 (verticalForms (E := E) (B := B) (f := f) M) U) (t : ℂ) (i : ι) (x : U.U i)
    (v : TangentSpace 𝓘(ℂ,B) (f x.val)) :
    TangentSequence.projection (E := E) (B := B) f x.val ((ambientLift (E := E) (B := B) (f := f) hHM σ a t i).val x v) = t • v := by
  change TangentSequence.projection (E := E) (B := B) f x.val (((a i).val x v : TangentSpace 𝓘(ℂ,E) x.val) +
    t • ((σ.lift i x).val v)) = t • v
  rw [map_add, map_smul, (σ.lift i x).property, ((a i).val x v).property, zero_add]

/-- Actual cochains b with df ∘ b = t·id have a unique vertical chart coordinate.
This identifies all degree-zero lift data, not just two distinguished lifts. -/
theorem existsUnique_coordinate (t : ℂ) (b : C0 M U)
    (projects : ∀ i (x : U.U i) v, TangentSequence.projection (E := E) (B := B) f x.val ((b i).val x v) = t • v) :
    ∃! a : C0 (verticalForms (E := E) (B := B) (f := f) M) U, ambientLift (E := E) (B := B) (f := f) hHM σ a t = b := by
  let raw (i : ι) := (b i).val - t • (fun x => (σ.lift i x).val)
  have vertical (i : ι) (x : U.U i) (v) : TangentSequence.projection (E := E) (B := B) f x.val (raw i x v) = 0 := by
    change TangentSequence.projection (E := E) (B := B) f x.val ((b i).val x v - t • (σ.lift i x).val v) = 0
    rw [map_sub, map_smul, projects, (σ.lift i x).property, sub_self]
  let a : C0 (verticalForms (E := E) (B := B) (f := f) M) U := fun i =>
    ⟨fun x => (raw i x).codRestrict _ (vertical i x), by
      change toAmbient (E := E) (B := B) (f := f) (U.U i) _ ∈ M.regular (U.U i)
      have eq : toAmbient (E := E) (B := B) (f := f) (U.U i)
          (fun x => (raw i x).codRestrict _ (vertical i x)) = raw i := rfl
      rw [eq]
      exact (M.regular _).sub_mem (b i).property ((M.regular _).smul_mem t (hHM _ (σ.regular i)))⟩
  have ha : ambientLift (E := E) (B := B) (f := f) hHM σ a t = b := by
    funext i
    apply Subtype.ext
    change ((b i).val - t • (fun x => (σ.lift i x).val)) +
      t • (fun x => (σ.lift i x).val) = (b i).val
    exact sub_add_cancel _ _
  refine ⟨a, ha, ?_⟩
  intro a' ha'
  funext i
  apply Subtype.ext
  funext x
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  have eq := congrArg (fun (k : C0 M U) => (k i).val x v) (ha'.trans ha.symm)
  exact add_right_cancel eq

/-- The Čech derivative in the ambient tangent bundle is exactly the vertical
inclusion of δa + t·c. This follows from the two coordinates on each overlap. -/
theorem ambientLift_delta (a : C0 (verticalForms (E := E) (B := B) (f := f) M) U) (t : ℂ) (i j : ι)
    (x : ↥(U.U i ⊓ U.U j)) (v : TangentSpace 𝓘(ℂ,B) (f x.val)) :
    (delta0 M U (ambientLift (E := E) (B := B) (f := f) hHM σ a t) i j).val x v =
      ((((delta0 (verticalForms (E := E) (B := B) (f := f) M) U a + t • cocycle (E := E) (B := B) (f := f) hHM σ) i j).val x v) : TangentSpace 𝓘(ℂ,E) x.val) := by
  change (((a j).val ⟨x.val, x.property.2⟩ v : TangentSpace 𝓘(ℂ,E) x.val) + t • (σ.lift j ⟨x.val, x.property.2⟩).val v) -
    (((a i).val ⟨x.val, x.property.1⟩ v : TangentSpace 𝓘(ℂ,E) x.val) + t • (σ.lift i ⟨x.val, x.property.1⟩).val v) =
    (((a j).val ⟨x.val, x.property.2⟩ v : TangentSpace 𝓘(ℂ,E) x.val) - ((a i).val ⟨x.val, x.property.1⟩ v : TangentSpace 𝓘(ℂ,E) x.val)) +
    t • ((σ.lift j ⟨x.val, x.property.2⟩).val v - (σ.lift i ⟨x.val, x.property.1⟩).val v)
  rw [smul_sub]
  abel

variable {G K : X → Type*} [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
  [∀ x, AddCommGroup (K x)] [∀ x, Module ℂ (K x)]
  {Q : Forms G} {W : Forms K} (D : DolbeaultData (verticalForms (E := E) (B := B) (f := f) M) Q W)
  (hol : KillsHolomorphic (E := E) (B := B) (f := f) D H)

/-- The inclusion of vertical zero-forms in ambient Hom zero-forms on an open. -/
def ambientSection (V : Opens X) : Section (verticalForms (E := E) (B := B) (f := f) M) V →ₗ[ℂ] Section M V where
  toFun a := ⟨toAmbient (E := E) (B := B) (f := f) V a.val, a.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Check the second component of the lift differential against an ambient
Dolbeault operator. The hypotheses are the coefficient inclusion chain rule
and vanishing on holomorphic sections, uniformly for every section on the
chart. No differential formula for a particular lift is assumed. -/
theorem ambientLift_dbar (a : C0 (verticalForms (E := E) (B := B) (f := f) M) U) (t : ℂ) (i : ι)
    {L : Type*} [AddCommGroup L] [Module ℂ L]
    (ambientD : Section M (U.U i) →ₗ[ℂ] L) (inclForm : Section Q (U.U i) →ₗ[ℂ] L)
    (natural : ∀ v : Section (verticalForms (E := E) (B := B) (f := f) M) (U.U i),
      ambientD (ambientSection (E := E) (B := B) (f := f) (U.U i) v) = inclForm (D.d0 _ v))
    (kills : ∀ b : Section M (U.U i), b.val ∈ H.regular (U.U i) → ambientD b = 0) :
    ambientD (ambientLift (E := E) (B := B) (f := f) hHM σ a t i) = inclForm (D.d0 _ (a i)) := by
  let s : Section M (U.U i) := ⟨fun x => (σ.lift i x).val, hHM _ (σ.regular i)⟩
  change ambientD (ambientSection (E := E) (B := B) (f := f) (U.U i) (a i) + t • s) = _
  rw [map_add, map_smul, natural, kills s (σ.regular i), smul_zero, add_zero]

/-- The class of the *identity*, calculated by the connecting homomorphism
on local tangent lifts. Its representative is the derivative of the cochain
of chart splittings, represented by (0,1) in the chart coordinates. -/
theorem tangent_connecting_one :
    cechBoundary (bicomplex U D) (cocycle (E := E) (B := B) (f := f) hHM σ)
      (cocycle_closed (E := E) (B := B) (f := f) hHM σ) (cocycle_holomorphic (E := E) (B := B) (f := f) hHM σ D hol) =
      extensionClass (E := E) (B := B) (f := f) hHM σ D hol := by
  exact cechBoundary_eq (bicomplex U D) _ _ _


/-- The global pure (1,0)-lift in these coordinates has vertical coordinate
γ and scalar 1. This is pointwise equality of actual tangent-valued maps. -/
theorem smoothLift_in_coordinates (n : SmoothConnection (E := E) (B := B) (f := f) M)
    (i : ι) (x : U.U i) :
    (ambientLift (E := E) (B := B) (f := f) hHM σ
      (correction (E := E) (B := B) (f := f) (U := U) hHM σ n) 1 i).val x = (n.lift x.val).val := by
  apply LinearMap.ext
  intro v
  change (n.lift x.val).val v - (σ.lift i x).val v + (1 : ℂ) • (σ.lift i x).val v = _
  rw [one_smul, sub_add_cancel]

/-- Use the global smooth lift to compute the same boundary directly by the
curvature representative. The analytic local-coordinate computation of the
curvature supplies the equation for the Dolbeault derivative below. -/
theorem tangent_connecting_eq_curvature
    (n : SmoothConnection (E := E) (B := B) (f := f) M) (r : C0 Q U)
    (glues : (bicomplex U D).delta01 r = 0) (closed : (bicomplex U D).dbar01 r = 0)
    (hr : (bicomplex U D).dbar0 (correction (E := E) (B := B) (f := f) (U := U) hHM σ n) = r) :
    cechBoundary (bicomplex U D) (cocycle (E := E) (B := B) (f := f) (U := U) hHM σ)
      (cocycle_closed (E := E) (B := B) (f := f) (U := U) hHM σ) (cocycle_holomorphic (E := E) (B := B) (f := f) (U := U) hHM σ D hol) =
      Extension.dolbeaultClass (bicomplex U D) r glues closed := by
  exact cechBoundary_eq_dolbeault (bicomplex U D) (cocycle hHM σ) r
    (correction hHM σ n) (cocycle_closed hHM σ) (cocycle_holomorphic hHM σ D hol)
    glues closed (delta_correction hHM σ n) hr

end Tangent
end NonlinearHodge.PaperGeometry.IdentityBoundary
