import ComplexFiberBundle.Geometry.FlatBundles.HolomorphicMonodromy
import ComplexFiberBundle.Geometry.HiggsBundles.HiggsBundlesAndMorphisms

/-!
Li–Sheng, arXiv:2602.13838v3, §5, Definition 5.2, line 1822
(`def:holomorphic_Higgs_field1`).

We use the complex manifolds of PaperGeometry and the holomorphic
submersions and tangent sections of Definition 1.6. The coordinate
identities below expose the imported differential, holomorphicity test
and geometric Lie bracket. The Higgs morphism acts on local sections.
-/

namespace NzLean.NonlinearHarmonicMetrics.Definition52

open NonlinearHodge.PaperGeometry
open NzLean.HiggsBundles.Definition16
open scoped Manifold

universe u

/-- The manifold data used by the imported geometry consist of a
finite-dimensional complex model and a compatible complex atlas on
a Hausdorff second-countable space. -/
def manifoldOfAtlas (X E : Type u)
    [n : NormedAddCommGroup E] [c : NormedSpace ℂ E]
    [d : FiniteDimensional ℂ E] [t : TopologicalSpace X]
    [a : ChartedSpace E X] [i : IsManifold 𝓘(ℂ, E) ⊤ X]
    [h : T2Space X] [b : SecondCountableTopology X] :
    ComplexManifold.{u} :=
  @ComplexManifold.mk X E n c d t a i h b

theorem manifoldOfAtlas_self (M : ComplexManifold.{u}) :
    manifoldOfAtlas M.carrier M.model = M := by
  rfl

/-- The fibration convention requires a holomorphic map with surjective
complex differential at every point. There is no additional requirement
of surjectivity of the underlying function. -/
def fibrationEquiv (S : ComplexManifold.{u}) :
    HolomorphicFibration S ≃
      (Σ X : ComplexManifold.{u}, {f : X.carrier → S.carrier //
        MDifferentiable 𝓘(ℂ, X.model) 𝓘(ℂ, S.model) f ∧
        ∀ x : X.carrier, Function.Surjective
          (mfderiv 𝓘(ℂ, X.model) 𝓘(ℂ, S.model) f x)}) where
  toFun p := ⟨p.X, ⟨p.f.toFun, ⟨p.f.holomorphic, p.submersive⟩⟩⟩
  invFun q := ⟨q.1, ⟨q.2.val, q.2.property.1⟩, q.2.property.2⟩
  left_inv := by
    intro p
    rfl
  right_inv := by
    intro q
    rfl

/-- The imported tangent fibers are the actual complex tangent spaces. -/
theorem tangentAt_eq (M : ComplexManifold.{u}) (x : M.carrier) :
    TangentAt M x = TangentSpace 𝓘(ℂ, M.model) x := by
  rfl

/-- A tangent field is a dependent section of the complex tangent bundle. -/
theorem tangentField_eq (M : ComplexManifold.{u}) :
    TangentField M = ((x : M.carrier) → TangentSpace 𝓘(ℂ, M.model) x) := by
  rfl

/-- The differential defining the vertical tangent bundle is the
complex manifold derivative of the underlying holomorphic map. -/
theorem holDifferential_apply {M N : ComplexManifold.{u}}
    (g : ComplexManifold.HolomorphicMap M N) (x : M.carrier)
    (b : TangentSpace 𝓘(ℂ, M.model) x) :
    holDifferential g x b =
      mfderiv 𝓘(ℂ, M.model) 𝓘(ℂ, N.model) g.toFun x b := by
  rfl

/-- In the chart e centered at a, the coordinate field at z is
De at e⁻¹(z) applied to the original vector at e⁻¹(z). This equality
unfolds the imported coordinate implementation at every argument z. -/
theorem chartField_coordinates (M : ComplexManifold.{u}) (a : M.carrier)
    (v : (y : M.carrier) → TangentSpace 𝓘(ℂ, M.model) y) (z : M.model) :
    let e := chartAt M.model a
    let d : M.model →L[ℂ] M.model :=
      mfderiv 𝓘(ℂ, M.model) 𝓘(ℂ, M.model)
        (fun y : M.carrier => e y) (e.symm z)
    chartField M a v z = d (v (e.symm z)) := by
  rfl

/-- Holomorphicity is complex differentiability of these coordinate
components at the chart image of each point of the open set. -/
theorem holomorphicOn_coordinates (M : ComplexManifold.{u})
    (v : TangentField M) (U : Set M.carrier) :
    IsHolomorphicOn M v U ↔
      ∀ x ∈ U, DifferentiableAt ℂ (chartField M x v) (chartAt M.model x x) := by
  rfl

/-- The section type uses the unique zero extension outside U.
The coordinate differentiability condition is imposed only inside U. -/
theorem holomorphicSections_coordinates (M : ComplexManifold.{u})
    (U : Set M.carrier) :
    HolomorphicSections M U =
      {v : ((x : M.carrier) → TangentSpace 𝓘(ℂ, M.model) x) //
        (∀ x ∈ U, DifferentiableAt ℂ (chartField M x v) (chartAt M.model x x)) ∧
        ∀ x : M.carrier, x ∉ U → v x = 0} := by
  rfl

/-- The holomorphic direct image over U consists precisely of holomorphic
fields over the inverse image of U annihilated there by Df. The imported
verticality condition outside that inverse image follows from the zero
extension and linearity of the differential. -/
def directImageSectionsEquiv {S : ComplexManifold.{u}}
    (p : HolomorphicFibration S) (U : Set S.carrier) :
    VerticalSections p U ≃
      {w : HolomorphicSections p.X (p.f.toFun ⁻¹' U) //
        ∀ x : p.X.carrier, p.f.toFun x ∈ U →
          mfderiv 𝓘(ℂ, p.X.model) 𝓘(ℂ, S.model) p.f.toFun x (w.val x) = 0} where
  toFun w := ⟨w.val, fun x _ => w.property x⟩
  invFun w := by
    refine ⟨w.val, ?_⟩
    intro x
    by_cases hx : p.f.toFun x ∈ U
    · exact w.property x hx
    · rw [w.val.property.2 x hx, map_zero]
  left_inv := by
    intro w
    rfl
  right_inv := by
    intro w
    rfl

/-- The imported Lie bracket is DW(V) minus DV(W) in the centered
chart, transported back by the differential of the inverse chart.
Here V and W are the coordinate fields verified above. -/
theorem fieldBracket_coordinates (M : ComplexManifold.{u})
    (v w : TangentField M) (x : M.carrier) :
    let e := chartAt M.model x
    let z := e x
    let V := chartField M x v
    let W := chartField M x w
    let d : M.model →L[ℂ] M.model :=
      mfderiv 𝓘(ℂ, M.model) 𝓘(ℂ, M.model)
        (fun y : M.model => e.symm y) z
    fieldBracket M v w x = d (fderiv ℂ W z (V z) - fderiv ℂ V z (W z)) := by
  rfl

/-- The alternating bracket of a field with itself evaluates to twice
the ordinary bracket of its two values, as in the paper's formula for
G^{2,0}. -/
theorem alternatingBracket_eq_double (M : ComplexManifold.{u})
    (v w : TangentField M) (x : M.carrier) :
    fieldBracket M v w x - fieldBracket M w v x =
      fieldBracket M v w x + fieldBracket M v w x := by
  let e := chartAt M.model x
  let z := e x
  let V := chartField M x v
  let W := chartField M x w
  let A := fderiv ℂ W z (V z)
  let B := fderiv ℂ V z (W z)
  let d : M.model →L[ℂ] M.model :=
    mfderiv 𝓘(ℂ, M.model) 𝓘(ℂ, M.model)
      (fun y : M.model => e.symm y) z
  change d (A - B) - d (B - A) = d (A - B) + d (A - B)
  rw [← neg_sub A B, map_neg, sub_neg_eq_add]

/-- Definition 5.2 on a fixed holomorphic fibration.

The family theta acts from TS(U) to the holomorphic direct image of
T_{X/S} on every open set U. Restriction compatibility is expressed by
agreement of representatives on the smaller open set. Additivity and
multiplication by local holomorphic functions express O_S-linearity,
with scalars pulled back along f on the target. Integrability is the
vanishing of the alternating bracket on all pairs of local sections. -/
structure HolomorphicHiggsMorphism {S : ComplexManifold.{u}}
    (p : HolomorphicFibration S) where
  theta (U : Set S.carrier) (hU : IsOpen U) :
    HolomorphicSections S U → VerticalSections p U
  restriction (U V : Set S.carrier) (hU : IsOpen U) (hV : IsOpen V)
      (hVU : V ⊆ U) (v : HolomorphicSections S U)
      (w : HolomorphicSections S V)
      (hw : ∀ s ∈ V, w.val s = v.val s)
      (x : p.X.carrier) (hx : p.f.toFun x ∈ V) :
    (theta V hV w).val.val x = (theta U hU v).val.val x
  additive (U : Set S.carrier) (hU : IsOpen U)
      (v w z : HolomorphicSections S U)
      (hz : ∀ s ∈ U, z.val s = v.val s + w.val s)
      (x : p.X.carrier) (hx : p.f.toFun x ∈ U) :
    (theta U hU z).val.val x =
      (theta U hU v).val.val x + (theta U hU w).val.val x
  scalar (U : Set S.carrier) (hU : IsOpen U) (a : S.carrier → ℂ)
      (ha : MDifferentiableOn 𝓘(ℂ, S.model) 𝓘(ℂ, ℂ) a U)
      (v w : HolomorphicSections S U)
      (hw : ∀ s ∈ U, w.val s = a s • v.val s)
      (x : p.X.carrier) (hx : p.f.toFun x ∈ U) :
    (theta U hU w).val.val x =
      a (p.f.toFun x) • (theta U hU v).val.val x
  integrable (U : Set S.carrier) (hU : IsOpen U)
      (v w : HolomorphicSections S U)
      (x : p.X.carrier) (hx : p.f.toFun x ∈ U) :
    fieldBracket p.X (theta U hU v).val.val (theta U hU w).val.val x -
      fieldBracket p.X (theta U hU w).val.val (theta U hU v).val.val x = 0

/-- Definition 5.2. A nonlinear Higgs bundle over S is the pair (f, θ)
of a holomorphic fibration and an integrable holomorphic Higgs field
on that fibration. -/
def HiggsBundle (S : ComplexManifold.{u}) :=
  Σ p : HolomorphicFibration S, HolomorphicHiggsMorphism p

/-- The pullback formulation of Definition 1.6 induces the sectionwise
morphism of Definition 5.2. Its restriction and module laws follow from
the evaluation lemmas for the existing complex-linear bundle map. -/
noncomputable def ofPullback {S : ComplexManifold.{u}}
    {p : HolomorphicFibration S} (H : HolomorphicHiggsField p) :
    HolomorphicHiggsMorphism p where
  theta := H.onSections
  restriction := by
    intro U V hU hV _ v w hw x hx
    exact onField_congr p H.theta (U := V) (v := w.val) (w := v.val) hw x hx
  additive := by
    intro U hU v w z hz x hx
    exact (onField_congr p H.theta (U := U) (v := z.val)
      (w := fun s => v.val s + w.val s) hz x hx).trans
      (onField_add p H.theta v.val w.val x)
  scalar := by
    intro U hU a _ v w hw x hx
    exact (onField_congr p H.theta (U := U) (v := w.val)
      (w := fun s => a s • v.val s) hw x hx).trans
      (onField_smul p H.theta a v.val x)
  integrable := by
    intro U hU v w x hx
    exact H.bracket_zero U hU v.val w.val v.property.1 w.property.1 x hx

/-- The induced action evaluates the original tensor on the tangent
vector at the corresponding base point. -/
theorem ofPullback_apply {S : ComplexManifold.{u}}
    {p : HolomorphicFibration S} (H : HolomorphicHiggsField p)
    (U : Set S.carrier) (hU : IsOpen U) (v : HolomorphicSections S U)
    (x : p.X.carrier) :
    ((ofPullback H).theta U hU v).val.val x =
      H.theta x (v.val (p.f.toFun x)) := by
  rfl

/-- Passage from the bundled pullback description preserves the
fibration and the induced action on holomorphic sections. -/
noncomputable def ofDefinition16 {S : ComplexManifold.{u}}
    (B : NonlinearHiggsBundle S) : HiggsBundle S :=
  ⟨B.fibration, ofPullback B.higgs⟩

end NzLean.NonlinearHarmonicMetrics.Definition52