import ComplexFiberBundle.Geometry.AssociatedBundles.VerticalFieldRetraction

noncomputable section
open Filter Set
open NonlinearHodge.PaperGeometry (ComplexManifold)
open NzLean.Arithmetic.AssociatedTau
open NzLean.ComplexGeometry.HolomorphicTau
open scoped Manifold ContDiff Topology Classical
namespace NzLean.HolomorphicConnections.RetractEffectiveDolbeaultPrimitives
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
universe u v w

section Forms

variable {S G K P Y : ComplexManifold.{u}} [Group G.carrier] [Group K.carrier]
  [MulAction G.carrier Y.carrier] [MulAction K.carrier Y.carrier]

/-- The representation-level splitting in the proof of Lemma 2.35,
transported to the Lie algebra of the effective group.

The imported HolomorphicTau.productSplitting obtains its linear left
inverse and intertwining equation from tauComplement hg h red. Its
proof then uses joint_iff with the composite coefficient functionals
for the inclusion and projection. Here we apply that theorem to K,
using precisely reductivity of K and finite dimensionality of H0 Y.
The final clause verifies holomorphicity of R itself on joint
vertical-field families in local product coordinates. -/
theorem effectiveRetraction (S : ComplexManifold.{u})
    (D : EffectivePresentation G K Y) (red : Reductive K)
    [FiniteDimensional ℂ (H0 Y)] :
    ∃ R : H0 Y →ₗ[ℂ] K.model,
      (∀ v : K.model, R (signedAction D v) = v) ∧
      (∀ (g : G.carrier) (Z : H0 Y),
        R (fieldChange D g Z) = adChange D g (R Z)) ∧
      (∀ (s : S.carrier) (F : S.carrier → H0 Y), ProductFieldAt S Y s F →
        ProductFieldAt S Y s (fun t => signedAction D (R (F t)))) ∧
      ∀ (u : S.model → H0 Y) (x : S.model),
        (∀ y : Y.carrier, ContDiffAt ℂ ∞
          (fun p : S.model × Y.model => fieldInChart Y y p.2 (u p.1))
          (x,(chartAt Y.model y) y)) →
        ∀ l : K.model →ₗ[ℂ] ℂ, ContDiffAt ℂ ∞ (fun z => l (R (u z))) x := by
  obtain ⟨r,hr,hinter,hinc,hproj⟩ :=
    productSplitting S D.groupHol D.actionHol red
  let R : H0 Y →ₗ[ℂ] K.model := (lieCoordinates D).symm.toLinearMap.comp r
  refine ⟨R,?_,?_,?_,?_⟩
  · intro v
    change (lieCoordinates D).symm
      (r (tauHat0 D.actionHol (lieCoordinates D v))) = v
    rw [hr (lieCoordinates D v),LinearEquiv.symm_apply_apply]
  · intro g Z
    apply (lieCoordinates D).injective
    rw [← adChange_coordinates D g (R Z)]
    change (lieCoordinates D) ((lieCoordinates D).symm (r (fieldChange D g Z))) =
      (effectiveRep D.groupHol D.actionHol).1 (D.q g)
        ((lieCoordinates D) ((lieCoordinates D).symm (r Z)))
    simp only [LinearEquiv.apply_symm_apply]
    exact hinter (D.q g) Z
  · intro s F hF
    have hp := hinc s (fun t => r (F t)) (hproj s F hF)
    have he : (fun t => signedAction D (R (F t))) =
        (fun t => tauHat0 D.actionHol (r (F t))) := by
      funext t
      change tauHat0 D.actionHol
        ((lieCoordinates D) ((lieCoordinates D).symm (r (F t)))) = _
      rw [LinearEquiv.apply_symm_apply]
    rw [he]
    exact hp
  · intro u x hu l
    exact (jointVertical_iff (Y := Y) u x).mp hu (l.comp R)

/-- Differential of a fibre transformation in tangent coordinates. -/
def pushY (Y : ComplexManifold.{u}) (f : Y.carrier → Y.carrier)
    (y : Y.carrier) (v : Y.model) : Y.model :=
  fderiv ℂ (fun z => (chartAt Y.model (f y)) (f ((chartAt Y.model y).symm z)))
    ((chartAt Y.model y) y) v

/-- The field representation is pushforward for the original G-action. -/
theorem fieldChange_push (D : EffectivePresentation G K Y)
    [FiniteDimensional ℂ (H0 Y)] (g : G.carrier) (Z : H0 Y) (y : Y.carrier) :
    (fieldChange D g Z).val (g • y) = pushY Y (fun t => g • t) y (Z.val y) := by
  have h : (fun t : Y.carrier => g • t) = fun t => D.q g • t :=
    funext (fun t => (D.acts g t).symm)
  rw [← D.acts g y,h]
  change pushY Y (fun t => D.q g • t) ((D.q g)⁻¹ • (D.q g • y))
      (Z.val ((D.q g)⁻¹ • (D.q g • y))) = _
  rw [inv_smul_smul]

theorem vertical_descent_iff (D : EffectivePresentation G K Y)
    [FiniteDimensional ℂ (H0 Y)] (g : G.carrier) (U Z : H0 Y) :
    U = fieldChange D g Z ↔ ∀ y : Y.carrier,
      U.val (g • y) = pushY Y (fun t => g • t) y (Z.val y) := by
  constructor
  · rintro rfl y
    exact fieldChange_push D g Z y
  · intro h
    apply Subtype.ext
    funext z
    obtain ⟨y,rfl⟩ : ∃ y : Y.carrier, g • y = z := ⟨g⁻¹ • z,smul_inv_smul _ _⟩
    exact (h y).trans (fieldChange_push D g Z y).symm

/-- Translate the principal chart's holomorphic section by a fixed g.
Values outside the chart give a total representative for derivatives
of germs in the chart. -/
def localFrame (B : Principal S G P) (i : S.carrier) (g : G.carrier)
    (t : S.carrier) : PrincipalFiber B t :=
  if ht : t ∈ B.domain i then
    actAt B ⟨B.lift i t,B.lift_proj i t ht⟩ g
  else ⟨B.lift t t,B.lift_proj t t (B.cover t)⟩

theorem localFrame_on (B : Principal S G P) (i : S.carrier) (g : G.carrier)
    (t : S.carrier) (ht : t ∈ B.domain i) :
    (localFrame B i g t).val = B.right (B.lift i t) g := by
  simp only [localFrame,dite_eq_left ht,actAt]

/-- Inverse product coordinates recover every frame over the chart. -/
theorem frame_coordinates (B : Principal S G P) (i s : S.carrier)
    (hi : s ∈ B.domain i) (p : PrincipalFiber B s) :
    localFrame B i (B.label i p.val) s = p := by
  apply Subtype.ext
  rw [localFrame_on B i _ s hi]
  have h := B.right_label i p.val (by rw [p.property]; exact hi)
  rw [p.property] at h
  exact h

theorem frame_through (B : Principal S G P) (s : S.carrier) (p : PrincipalFiber B s) :
    ∃ g : G.carrier, localFrame B s g s = p ∧
      ∀ᶠ t in 𝓝 s, Regular S P t (B.lift s t) (B.lift s) ∧
        (localFrame B s g t).val = B.right (B.lift s t) g := by
  refine ⟨B.label s p.val,frame_coordinates B s s (B.cover s) p,?_⟩
  filter_upwards [(B.domain_open s).mem_nhds (B.cover s)] with t ht
  exact ⟨B.lift_hol s t ht,localFrame_on B s _ t ht⟩

/-- In an induced principal product chart of Q = P_eff, the coordinate
of the class of p is q(label i p). Descent in the original frames is
equivalent to unique descent in these effective frames. This applies
pointwise to the adjoint and vertical-field coefficients below. -/
theorem effective_frame_descent {U : Type v} (B : Principal S G P)
    (D : EffectivePresentation G K Y) (i s : S.carrier) (hi : s ∈ B.domain i)
    (ρ : K.carrier → U → U) (f : PrincipalFiber B s → U) :
    (∀ p g, f p = ρ (D.q g) (f (actAt B p g))) ↔
      ∃! u : K.carrier → U,
        (∀ k a, u k = ρ a (u (k*a))) ∧
        ∀ p : PrincipalFiber B s, u (D.q (B.label i p.val)) = f p := by
  have label (g : G.carrier) : B.label i (localFrame B i g s).val = g := by
    rw [localFrame_on B i g s hi]
    exact B.label_right i s hi g
  have act (g a : G.carrier) :
      actAt B (localFrame B i g s) a = localFrame B i (g*a) s := by
    apply Subtype.ext
    change B.right (localFrame B i g s).val a = (localFrame B i (g*a) s).val
    rw [localFrame_on B i g s hi,localFrame_on B i (g*a) s hi,B.right_mul]
  constructor
  · intro h
    have step (g a : G.carrier) : f (localFrame B i g s) =
        ρ (D.q a) (f (localFrame B i (g*a) s)) := by
      have e := h (localFrame B i g s) a
      rw [act g a] at e
      exact e
    have same (g a : G.carrier) (e : D.q g = D.q a) :
        f (localFrame B i g s) = f (localFrame B i a s) := by
      have h₁ := step g (g⁻¹*a)
      rw [map_mul,map_inv,e,inv_mul_cancel,← mul_assoc,mul_inv_cancel,one_mul] at h₁
      have h₂ := step a 1
      rw [map_one,mul_one] at h₂
      exact h₁.trans h₂.symm
    let rep : K.carrier → G.carrier := fun k => Classical.choose (D.onto k)
    have hrep (k : K.carrier) : D.q (rep k) = k := Classical.choose_spec (D.onto k)
    let u : K.carrier → U := fun k => f (localFrame B i (rep k) s)
    have hu (g : G.carrier) : u (D.q g) = f (localFrame B i g s) :=
      same (rep (D.q g)) g (hrep (D.q g))
    refine ⟨u,⟨?_,?_⟩,?_⟩
    · intro k b
      obtain ⟨g,rfl⟩ := D.onto k
      obtain ⟨a,rfl⟩ := D.onto b
      rw [← map_mul D.q g a,hu g,hu (g*a)]
      exact step g a
    · intro p
      rw [hu,frame_coordinates B i s hi p]
    · intro v hv
      funext k
      obtain ⟨g,rfl⟩ := D.onto k
      have e := hv.2 (localFrame B i g s)
      rw [label g] at e
      exact e.trans (hu g).symm
  · rintro ⟨u,⟨hu,hr⟩,_⟩ p g
    have hk (a : G.carrier) : u (D.q a) = f (localFrame B i a s) := by
      have e := hr (localFrame B i a s)
      rw [label a] at e
      exact e
    have he := hu (D.q (B.label i p.val)) (D.q g)
    rw [← map_mul D.q (B.label i p.val) g,hk (B.label i p.val),
      hk (B.label i p.val * g),← act (B.label i p.val) g,
      frame_coordinates B i s hi p] at he
    exact he

/-- Express a fixed coordinate vector in the preferred tangent
coordinates at the point with chart coordinate z. -/
def chartVector (S : ComplexManifold.{u}) (s : S.carrier)
    (z ξ : S.model) : S.model :=
  let e := chartAt S.model s
  let t := e.symm z
  fderiv ℂ (fun w : S.model => (chartAt S.model t) (e.symm w)) z ξ

/-- At the chart centre the coordinate direction represents ξ itself. -/
theorem chartVector_center (S : ComplexManifold.{u}) (s : S.carrier) (ξ : S.model) :
    chartVector S s ((chartAt S.model s) s) ξ = ξ := by
  let e := chartAt S.model s
  have he : s ∈ e.source := mem_chart_source _ _
  have eq : (fun z => e (e.symm z)) =ᶠ[𝓝 (e s)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source he)] with z hz
    exact e.right_inv hz
  have hd : HasFDerivAt (fun z => e (e.symm z))
      (ContinuousLinearMap.id ℂ S.model) (e s) :=
    (hasFDerivAt_id _).congr_of_eventuallyEq eq
  change fderiv ℂ (fun w => (chartAt S.model (e.symm (e s))) (e.symm w))
    (e s) ξ = ξ
  rw [e.left_inv he]
  exact congrArg (fun L : S.model →L[ℂ] S.model => L ξ) hd.fderiv

def ScalarSmooth (S : ComplexManifold.{u}) (s : S.carrier)
    (a : S.model → ℂ) : Prop :=
  letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
  ContDiffAt ℝ ∞ a ((chartAt S.model s) s)

/-- The antiholomorphic part of the real differential. The minus
sign puts the holomorphic argument first in the mixed form. -/
def mixedDerivative (S : ComplexManifold.{u}) (s : S.carrier)
    (η : S.model) (a : S.model → ℂ) : ℂ :=
  letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
  let d := fderiv ℝ a ((chartAt S.model s) s)
  Neg.neg ((d η + Complex.I * d (Complex.I • η)) / 2)

abbrev Components10 (B : Principal S G P) (V : Type v)
    [AddCommGroup V] [Module ℂ V] :=
  ∀ s : S.carrier, PrincipalFiber B s → (S.model →ₗ[ℂ] V)

abbrev Components11 (B : Principal S G P) (V : Type v)
    [AddCommGroup V] [Module ℂ V] :=
  ∀ s : S.carrier, PrincipalFiber B s →
    (S.model →ₗ[ℂ] (S.model →ₛₗ[starRingEnd ℂ] V))

variable {V : Type v} [AddCommGroup V] [Module ℂ V]

def read10 (B : Principal S G P) (b : Components10 B V)
    (s i : S.carrier) (g : G.carrier) (ξ z : S.model) : V :=
  let t := (chartAt S.model s).symm z
  b t (localFrame B i g t) (chartVector S s z ξ)

theorem read10_center (B : Principal S G P) (b : Components10 B V)
    (s i : S.carrier) (g : G.carrier) (ξ : S.model) :
    read10 B b s i g ξ ((chartAt S.model s) s) = b s (localFrame B i g s) ξ := by
  let e := chartAt S.model s
  have he : s ∈ e.source := mem_chart_source _ _
  change b (e.symm (e s)) (localFrame B i g (e.symm (e s)))
    (chartVector S s (e s) ξ) = _
  rw [e.left_inv he]
  exact congrArg (fun v => b s (localFrame B i g s) v) (chartVector_center S s ξ)

def Smooth10 (B : Principal S G P) (b : Components10 B V) : Prop :=
  ∀ (s i : S.carrier), s ∈ B.domain i →
    ∀ (g : G.carrier) (ξ : S.model) (l : V →ₗ[ℂ] ℂ),
      ScalarSmooth S s (fun z => l (read10 B b s i g ξ z))

def Smooth11 (B : Principal S G P) (a : Components11 B V) : Prop :=
  ∀ (s i : S.carrier), s ∈ B.domain i →
    ∀ (g : G.carrier) (ξ η : S.model) (l : V →ₗ[ℂ] ℂ),
      ScalarSmooth S s (fun z =>
        let t := (chartAt S.model s).symm z
        l (a t (localFrame B i g t) (chartVector S s z ξ) (chartVector S s z η)))

/-- Associated forms use the principal frame convention in which
the value at p is the transition applied to the value at pg.
For representations through q, effective_frame_descent identifies
these coefficients with those in the principal frames of Q. -/
abbrev Form10 (B : Principal S G P) (ρ : G.carrier → V → V) :=
  { b : Components10 B V // Smooth10 B b ∧
    ∀ (s : S.carrier) (p : PrincipalFiber B s) (g : G.carrier) (ξ : S.model),
      b s p ξ = ρ g (b s (actAt B p g) ξ) }

/-- The first slot is complex linear and the second conjugate linear. -/
abbrev Form11 (B : Principal S G P) (ρ : G.carrier → V → V) :=
  { a : Components11 B V // Smooth11 B a ∧
    ∀ (s : S.carrier) (p : PrincipalFiber B s) (g : G.carrier) (ξ η : S.model),
      a s p ξ η = ρ g (a s (actAt B p g) ξ η) }

/-- Smooth W-valued forms in the principal product charts of X.
Coefficients are holomorphic tangent fields on Y. Evaluation tests
smoothness and the vertical tangent differential gives descent.
The holomorphic structure is characterized by jointVertical_iff. -/
abbrev Vertical10 (B : Principal S G P) :=
  { b : Components10 B (H0 Y) //
    (∀ (s i : S.carrier), s ∈ B.domain i →
      ∀ (g : G.carrier) (ξ : S.model) (y : Y.carrier) (a : Y.model →ₗ[ℂ] ℂ),
        ScalarSmooth S s (fun z => a ((read10 B b s i g ξ z).val y))) ∧
    ∀ (s : S.carrier) (p : PrincipalFiber B s) (g : G.carrier) (ξ : S.model)
      (y : Y.carrier), (b s p ξ).val (g • y) =
        pushY Y (fun t => g • t) y ((b s (actAt B p g) ξ).val y) }

theorem vertical_smooth (B : Principal S G P) [FiniteDimensional ℂ (H0 Y)]
    (β : Vertical10 (Y := Y) B) : Smooth10 B β.val := by
  intro s i hi g ξ l
  letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
  exact finiteTests ℝ (read10 B β.val s i g ξ) ((chartAt S.model s) s)
    (β.property.1 s i hi g ξ) l

/-- Finite evaluations identify the smooth vertical-field forms with
the effective associated-field forms, preserving their coefficients. -/
def verticalCoordinates (B : Principal S G P) (D : EffectivePresentation G K Y)
    [FiniteDimensional ℂ (H0 Y)] :
    Vertical10 (Y := Y) B ≃ Form10 B (fieldChange D) where
  toFun β := by
    refine ⟨β.val,⟨vertical_smooth B β,?_⟩⟩
    intro s p g ξ
    exact (vertical_descent_iff D g _ _).mpr (β.property.2 s p g ξ)
  invFun b := by
    refine ⟨b.val,⟨?_,?_⟩⟩
    · intro s i hi g ξ y a
      exact b.property.1 s i hi g ξ (a.comp (evaluateField Y y))
    · intro s p g ξ
      exact (vertical_descent_iff D g _ _).mp (b.property.2 s p g ξ)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The equation a = ∂̄b in holomorphic principal frames, evaluated
on all tangent directions and all complex coefficient functionals.
The real Fréchet derivative is taken after reading b on a fixed
coordinate direction, so it differentiates precisely the coefficients
of the local (1,0)-form. -/
def HasDbar (B : Principal S G P) (b : Components10 B V)
    (a : ∀ s : S.carrier, PrincipalFiber B s → S.model → S.model → V) : Prop :=
  ∀ (s i : S.carrier), s ∈ B.domain i →
    ∀ (g : G.carrier) (ξ η : S.model) (l : V →ₗ[ℂ] ℂ),
      l (a s (localFrame B i g s) ξ η) =
        mixedDerivative S s η (fun z => l (read10 B b s i g ξ z))

/-- A fixed complex linear coefficient map has a fixed matrix in
principal product frames. Testing with the composite functional makes
both sides derivatives of the same scalar function. -/
theorem map_dbar {U : Type w} [AddCommGroup U] [Module ℂ U]
    (B : Principal S G P) (r : V →ₗ[ℂ] U) (b : Components10 B V)
    (a : ∀ s : S.carrier, PrincipalFiber B s → S.model → S.model → V)
    (h : HasDbar B b a) :
    HasDbar (V := U) B (fun s p => r.comp (b s p))
      (fun s p ξ η => r (a s p ξ η)) := by
  intro s i hi g ξ η l
  exact h s i hi g ξ η (l.comp r)

/-- Recovery of the adjoint-valued Dolbeault primitive in the proof
of Corollary 3.8. Here K presents G_eff, adChange is Ad(q(g)),
and signedAction is the effective infinitesimal action. The hypothesis
is τ̂(α) = ∂̄_W β and the conclusion is α = ∂̄_(ad Q) γ.
Both forms are arbitrary smooth forms of the indicated bidegrees. -/
theorem recoverEffectiveAdjointPrimitive (B : Principal S G P)
    (_hg : ComplexGroup G) (_ha : HolAction G Y)
    (D : EffectivePresentation G K Y) (red : Reductive K)
    [FiniteDimensional ℂ (H0 Y)]
    (α : Form11 B (adChange D)) (β : Vertical10 (Y := Y) B)
    (h : HasDbar B β.val
      (fun s p ξ η => signedAction D (α.val s p ξ η))) :
    ∃ γ : Form10 B (adChange D),
      HasDbar B γ.val (fun s p ξ η => α.val s p ξ η) := by
  let b : Form10 B (fieldChange D) := verticalCoordinates B D β
  have hread : b.val = β.val := rfl
  obtain ⟨R,left,equivariant,_⟩ := effectiveRetraction S D red
  -- Apply the holomorphic coefficient retraction to β.
  let γ : Components10 B K.model := fun s p => R.comp (b.val s p)
  have hsm : Smooth10 B γ := by
    intro s i hi g ξ l
    exact b.property.1 s i hi g ξ (l.comp R)
  have heq : ∀ (s : S.carrier) (p : PrincipalFiber B s)
      (g : G.carrier) (ξ : S.model),
      γ s p ξ = adChange D g (γ s (actAt B p g) ξ) := by
    intro s p g ξ
    have hb := b.property.2 s p g ξ
    exact (congrArg R hb).trans (equivariant g _)
  refine ⟨⟨γ,⟨hsm,heq⟩⟩,?_⟩
  have hd := map_dbar B R b.val
    (fun s p ξ η => signedAction D (α.val s p ξ η)) (by
      rw [hread]
      exact h)
  intro s i hi g ξ η l
  exact (congrArg l (left (α.val s (localFrame B i g s) ξ η))).symm.trans
    (hd s i hi g ξ η l)

end Forms

end NzLean.HolomorphicConnections.RetractEffectiveDolbeaultPrimitives

end
