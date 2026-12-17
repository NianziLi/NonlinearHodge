import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.CategoryTheory.Endomorphism
import ComplexFiberBundle.Geometry.ComplexBundles.Splittings
import ComplexFiberBundle.Geometry.ComplexBundles.TangentSequence
import ComplexFiberBundle.Geometry.FlatBundles.HolomorphicMonodromy
import ComplexFiberBundle.Geometry.ParallelTransport.ProperHorizontalLift
import ComplexFiberBundle.Geometry.ParallelTransport.SmoothCompleteProducts
import ComplexFiberBundle.Geometry.FlatBundles.CompleteBundleCategory

/-!
Li and Sheng, Connections, metrics and Higgs fields on complex fiber
bundles, arXiv:2602.13838v3, Introduction, Definition 1.10, line 313,
and the preceding model metric assumption.

The Introduction defines a holomorphic fibration as a holomorphic
submersion. We use the transverse holomorphic foliation description of
flatness and the project's smooth horizontal lifting predicate.
Holonomy is expressed by the action of the fundamental groupoid on
the actual fibers, with a factorization at the chosen base point.

The manifold and splitting specifications below expose the fields of
HolomorphicMonodromy.ComplexManifold and the defining subtype of
Splittings.Splitting used by TangentSequence.HorizontalLift.
The definition of fibration in the Introduction does not impose
surjectivity separately. We retain the project's convention concerning
empty manifolds and prove precisely when the projection of a bundle
with a holonomy reduction is surjective.
-/

noncomputable section

namespace ComplexFiberBundle.Geometry.FlatBundles.KahlerHolonomy

open CategoryTheory Filter
open NonlinearHodge
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.FlatCharts
open NonlinearHodge.PaperGeometry.FlatCharts.CompleteBundle
open scoped Manifold ContDiff Topology

universe u

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

/-- The geometric hypotheses on every manifold used below. The final
identity reconstructs the imported object from its complete list of
fields. In particular its complex model is finite dimensional and its
complex atlas is compatible, Hausdorff and second countable. -/
theorem complexManifold_spec (M : ComplexManifold.{u}) :
    FiniteDimensional ℂ M.model ∧
    IsManifold 𝓘(ℂ,M.model) ⊤ M.carrier ∧
    T2Space M.carrier ∧ SecondCountableTopology M.carrier ∧
    @ComplexManifold.mk M.carrier M.model
      (M.normModel : NormedAddCommGroup M.model)
      (M.complexModel : NormedSpace ℂ M.model)
      M.finiteModel (M.topology : TopologicalSpace M.carrier)
      (M.charted : ChartedSpace M.model M.carrier)
      M.smoothAtlas M.hausdorff M.countableBasis = M :=
  ⟨M.finiteModel, M.smoothAtlas, M.hausdorff, M.countableBasis, rfl⟩

/-- Morphisms in the project's complex manifold category are exactly
holomorphic maps, with no additional conditions on their underlying functions. -/
theorem morphism_iff_holomorphic (X Y : ComplexManifold.{u})
    (f : X.carrier → Y.carrier) :
    (∃ a : X ⟶ Y, a.toFun = f) ↔
      MDifferentiable 𝓘(ℂ,X.model) 𝓘(ℂ,Y.model) f := by
  constructor
  · rintro ⟨a, rfl⟩
    exact a.holomorphic
  · intro hf
    exact ⟨(⟨f, hf⟩ : ComplexManifold.HolomorphicMap X Y), rfl⟩

/-- The self-isomorphisms underlying the automorphism group are
precisely pairs of mutually inverse holomorphic maps. -/
theorem automorphism_iff_biholomorphic (Y : ComplexManifold.{u})
    (f g : Y.carrier → Y.carrier) :
    (∃ a : CategoryTheory.Aut Y,
      a.asIso.hom.toFun = f ∧ a.asIso.inv.toFun = g) ↔
    MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) f ∧
    MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) g ∧
    (∀ y, g (f y) = y) ∧ (∀ y, f (g y) = y) := by
  constructor
  · rintro ⟨a, rfl, rfl⟩
    refine ⟨a.asIso.hom.holomorphic, a.asIso.inv.holomorphic, ?_, ?_⟩
    · intro y
      exact congrArg (fun k : Y ⟶ Y => k.toFun y) a.asIso.hom_inv_id
    · intro y
      exact congrArg (fun k : Y ⟶ Y => k.toFun y) a.asIso.inv_hom_id
  · rintro ⟨hf, hg, hgf, hfg⟩
    let e : Y ≅ Y :=
      { hom := (⟨f, hf⟩ : ComplexManifold.HolomorphicMap Y Y)
        inv := (⟨g, hg⟩ : ComplexManifold.HolomorphicMap Y Y)
        hom_inv_id := by
          apply ComplexManifold.HolomorphicMap.ext
          intro y
          exact hgf y
        inv_hom_id := by
          apply ComplexManifold.HolomorphicMap.ext
          intro y
          exact hfg y }
    exact ⟨⟨e⟩, rfl, rfl⟩

/-- Unfolding the imported HorizontalLift, projection and
Splittings.Splitting gives exactly the subtype of complex-linear
right inverses of the actual manifold differential. -/
theorem horizontalLift_eq_rightInverses (X S : ComplexManifold.{u})
    (f : X ⟶ S) (x : X.carrier) :
    TangentSequence.HorizontalLift (E := X.model) (B := S.model) f.toFun x =
      {σ : TangentSpace 𝓘(ℂ,S.model) (f.toFun x) →ₗ[ℂ]
          TangentSpace 𝓘(ℂ,X.model) x //
        ∀ v, mfderiv 𝓘(ℂ,X.model) 𝓘(ℂ,S.model) f.toFun x (σ v) = v} :=
  rfl

/-- A flat holomorphic splitting in the transverse foliation description
of the Introduction. Each horizontal lift is a right inverse of the
differential of the projection. The holomorphic first integrals have
differential kernel equal to the horizontal distribution. -/
structure FlatHolomorphicBundle (S : ComplexManifold.{u}) where
  total : ComplexManifold.{u}
  projection : total ⟶ S
  lift : ∀ x, TangentSequence.HorizontalLift (E := total.model)
    (B := S.model) projection.toFun x
  flat (x : total.carrier) :
    ∃ Z : ComplexManifold.{u}, Nonempty (FirstIntegral lift Z x)

variable {S : ComplexManifold.{u}}

namespace FlatHolomorphicBundle

/-- Forget the auxiliary trivializations and completeness certificate
of the project's geometric Riemann–Hilbert object. -/
def ofCompleteBundle (P : CompleteBundle S) : FlatHolomorphicBundle S where
  total := P.total
  projection := P.projection
  lift := P.lift
  flat x := ⟨P.transverse, ⟨P.firstIntegral x⟩⟩

variable (D : FlatHolomorphicBundle S)

/-- The splitting equation for the holomorphic tangent sequence. -/
theorem lift_rightInverse (x : D.total.carrier)
    (v : TangentSpace 𝓘(ℂ,S.model) (D.projection.toFun x)) :
    mfderiv 𝓘(ℂ,D.total.model) 𝓘(ℂ,S.model) D.projection.toFun x
      ((D.lift x).val v) = v :=
  (D.lift x).property v

/-- The projection is a holomorphic submersion at every point. -/
theorem differential_surjective (x : D.total.carrier) :
    Function.Surjective
      (mfderiv 𝓘(ℂ,D.total.model) 𝓘(ℂ,S.model) D.projection.toFun x) := by
  intro v
  exact ⟨(D.lift x).val v, D.lift_rightInverse x v⟩

/-- A first integral detects precisely the original horizontal vectors. -/
theorem horizontal_iff {Z : ComplexManifold.{u}} {x : D.total.carrier}
    (F : FirstIntegral D.lift Z x) (y : D.total.carrier) (hy : y ∈ F.domain)
    (v : TangentSpace 𝓘(ℂ,D.total.model) y) :
    v ∈ LinearMap.range (D.lift y).val ↔
      mfderiv 𝓘(ℂ,D.total.model) 𝓘(ℂ,Z.model) F.label y v = 0 := by
  rw [← F.kernel y hy, LinearMap.mem_ker]
  exact Iff.rfl

/-- In first-integral coordinates a horizontal path has locally
constant transverse label. This also describes horizontal transport
along the continuous paths used by the fundamental groupoid. -/
def Lifts (c : unitInterval → S.carrier)
    (q : unitInterval → D.total.carrier) : Prop :=
  Continuous q ∧ (∀ t, D.projection.toFun (q t) = c t) ∧
    ∀ (t : unitInterval) (Z : ComplexManifold.{u})
      (F : FirstIntegral D.lift Z (q t)),
      ∃ U : Set unitInterval, IsOpen U ∧ t ∈ U ∧
        ∀ r ∈ U, q r ∈ F.domain ∧ F.label (q r) = F.label (q t)

/-- Flatness supplies a local label at every point of a horizontal path. -/
theorem Lifts.hasLocalLabel {c : unitInterval → S.carrier}
    {q : unitInterval → D.total.carrier} (h : D.Lifts c q)
    (t : unitInterval) :
    ∃ (Z : ComplexManifold.{u}) (F : FirstIntegral D.lift Z (q t))
      (U : Set unitInterval), IsOpen U ∧ t ∈ U ∧
        ∀ r ∈ U, q r ∈ F.domain ∧ F.label (q r) = F.label (q t) := by
  obtain ⟨Z, ⟨F⟩⟩ := D.flat (q t)
  exact ⟨Z, F, h.2.2 t Z F⟩

/-- Completeness as defined immediately before the Riemann–Hilbert
theorem in the Introduction. -/
def IsComplete : Prop :=
  PlaqueAtlas.SmoothComplete D.lift

/-- Expanding SmoothComplete, LiftTo and horizontalVelocity exhibits
the initial value, projection and horizontal differential equation
throughout the closed interval. The derivatives at both endpoints
are taken within the interval. The base path is tested by smooth
extension in a neighborhood of each point of the interval. -/
theorem isComplete_iff :
    D.IsComplete ↔
      ∀ γ : ℝ → S.carrier,
        (∀ t ∈ unitInterval,
          ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,S.model) ∞ γ t) →
        ∀ x : D.total.carrier, D.projection.toFun x = γ 0 →
          ∃ c : ℝ → D.total.carrier, c 0 = x ∧
            ∀ t ∈ Set.Icc (0 : ℝ) 1, D.projection.toFun (c t) = γ t ∧
              HasMFDerivWithinAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D.total.model) c
                (Set.Icc 0 1) t
                (((D.lift (c t)).val.toContinuousLinearMap.restrictScalars ℝ).comp
                  (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,S.model) γ t)) :=
  Iff.rfl

/-- The geometric objects of the existing correspondence have the
required completeness certificate. -/
theorem ofCompleteBundle_isComplete (P : CompleteBundle S) :
    (ofCompleteBundle P).IsComplete :=
  P.complete

/-- The graph of parallel transport on the original total space. -/
def Joins {s t : S.carrier} (p : Path s t) (x y : D.total.carrier) : Prop :=
  ∃ q : unitInterval → D.total.carrier,
    q 0 = x ∧ q 1 = y ∧ D.Lifts (fun r => p r) q

end FlatHolomorphicBundle

/-- A biholomorphic identification with the actual fiber. Holomorphicity
of the inverse on the fiber is expressed by local holomorphic extensions
in the submersion charts of the ambient total space. -/
structure FiberIdentification (D : FlatHolomorphicBundle S) (s : S.carrier)
    (Y : ComplexManifold.{u}) where
  incl : Y ⟶ D.total
  over (y : Y.carrier) : D.projection.toFun (incl.toFun y) = s
  fiber (x : D.total.carrier) (hx : D.projection.toFun x = s) :
    ∃! y : Y.carrier, incl.toFun y = x
  inverseHolomorphic (y : Y.carrier) :
    ∃ U : Set D.total.carrier, IsOpen U ∧ incl.toFun y ∈ U ∧
      ∃ r : D.total.carrier → Y.carrier,
        MDifferentiableOn 𝓘(ℂ,D.total.model) 𝓘(ℂ,Y.model) r U ∧
        ∀ z : Y.carrier, incl.toFun z ∈ U → r (incl.toFun z) = z

/-- Fiber identifications preserve exactly the nonemptiness of the
fibers of the original projection. -/
theorem surjective_iff_nonempty_fibers {D : FlatHolomorphicBundle S}
    (T : FundamentalGroupoid S.carrier ⥤ ComplexManifold.{u})
    (e : ∀ s : S.carrier, FiberIdentification D s (T.obj (.mk s))) :
    Function.Surjective D.projection.toFun ↔
      ∀ s : S.carrier, Nonempty (T.obj (.mk s)).carrier := by
  constructor
  · intro h s
    obtain ⟨x, hx⟩ := h s
    obtain ⟨y, _, _⟩ := (e s).fiber x hx
    exact ⟨y⟩
  · intro h s
    obtain ⟨y⟩ := h s
    exact ⟨(e s).incl.toFun y, (e s).over y⟩

/-- In a complex manifold, a subset stable under passage along paths
is open. A sufficiently small ball in a preferred chart supplies the
paths, including in dimension zero. -/
private theorem open_of_path_stable (A : Set S.carrier)
    (h : ∀ x y : S.carrier, x ∈ A → Path x y → y ∈ A) : IsOpen A := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let e := chartAt S.model x
  have hs : x ∈ e.source := mem_chart_source S.model x
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hs)
  have hnear : ∀ᶠ y in 𝓝 x, e y ∈ Metric.ball (e x) r :=
    (e.continuousAt hs).eventually (Metric.ball_mem_nhds (e x) hr)
  filter_upwards [e.open_source.mem_nhds hs, hnear] with y hy hey
  let line : unitInterval → S.model := fun t => e x + t.val • (e y - e x)
  have hline : Continuous line := by
    unfold line
    exact continuous_const.add (continuous_subtype_val.smul continuous_const)
  have hnorm : ‖e y - e x‖ < r := by
    rw [← dist_eq_norm]
    exact hey
  have hmem (t : unitInterval) : line t ∈ e.target := by
    apply hball
    change e x + t.val • (e y - e x) ∈ Metric.ball (e x) r
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg t.property.1]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left (norm_nonneg _) t.property.2) hnorm
  have hc : Continuous (fun t => e.symm (line t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (e.symm.continuousAt (hmem t)).comp
      (show ContinuousAt line t from hline.continuousAt)
  exact h x y hx
    { toFun := fun t => e.symm (line t)
      continuous_toFun := hc
      source' := by
        change e.symm (e x + (0 : ℝ) • (e y - e x)) = x
        rw [zero_smul, add_zero, e.left_inv hs]
      target' := by
        change e.symm (e x + (1 : ℝ) • (e y - e x)) = y
        rw [one_smul, add_comm (e x), sub_add_cancel, e.left_inv hy] }

/-- On a connected base the nonempty fibers of a local system form
an open and closed subset. Thus one nonempty fiber suffices. -/
private theorem transport_nonempty [ConnectedSpace S.carrier]
    (T : FundamentalGroupoid S.carrier ⥤ ComplexManifold.{u})
    (s : S.carrier) (hs : Nonempty (T.obj (.mk s)).carrier)
    (t : S.carrier) : Nonempty (T.obj (.mk t)).carrier := by
  let A : Set S.carrier := {x | Nonempty (T.obj (.mk x)).carrier}
  have hp : ∀ x y : S.carrier, x ∈ A → Path x y → y ∈ A := by
    intro x y hx p
    change Nonempty (T.obj (.mk x)).carrier at hx
    obtain ⟨z⟩ := hx
    exact ⟨(T.map (show FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y
      from ⟦p⟧)).toFun z⟩
  have ho := open_of_path_stable (S := S) A hp
  have hc : IsOpen Aᶜ := by
    apply open_of_path_stable (S := S)
    intro x y hx p hy
    exact hx (hp y x hy p.symm)
  change t ∈ A
  by_contra ht
  have hu : (Set.univ : Set S.carrier) ⊆ A ∪ Aᶜ :=
    fun x _ => Classical.em (x ∈ A)
  have hbad := isPreconnected_univ A Aᶜ ho hc hu
    ⟨s, Set.mem_univ s, hs⟩ ⟨t, Set.mem_univ t, ht⟩
  rw [Set.univ_inter] at hbad
  obtain ⟨x, hx, hnx⟩ := hbad
  exact hnx hx

/-- The forward Riemann–Hilbert correspondence characterized on every
path. Equality of graphs requires existence of horizontal transport
and agreement of every horizontal endpoint with the functor. -/
def IsTransport (D : FlatHolomorphicBundle S)
    (T : FundamentalGroupoid S.carrier ⥤ ComplexManifold.{u})
    (e : ∀ s : S.carrier, FiberIdentification D s (T.obj (.mk s))) : Prop :=
  ∀ (s t : S.carrier) (p : Path s t)
    (y : (T.obj (.mk s)).carrier) (z : (T.obj (.mk t)).carrier),
    (T.map (show FundamentalGroupoid.mk s ⟶ FundamentalGroupoid.mk t
      from ⟦p⟧)).toFun y = z ↔
      D.Joins p ((e s).incl.toFun y) ((e t).incl.toFun z)

/-- The existing geometric monodromy functor of Theorem 1.8 (= 3.21). -/
def projectSystem (P : CompleteBundle S) :
    FundamentalGroupoid S.carrier ⥤ ComplexManifold.{u} :=
  (CompleteBundle.monodromy (B := S)).obj P

/-- The project's functor on a represented path is the endpoint map
of its horizontal atlas. -/
theorem projectSystem_path (P : CompleteBundle S) {s t : S.carrier}
    (p : Path s t) (y : ((projectSystem P).obj (.mk s)).carrier) :
    ((projectSystem P).map
      (show FundamentalGroupoid.mk s ⟶ FundamentalGroupoid.mk t
        from ⟦p⟧)).toFun y =
      ((toAtlasBundle (B := S)).obj P).endpoint p y := by
  rfl

/-- A real bilinear tensor in the complex manifold's tangent model.
The preferred chart identifies the tangent space with Y.model. -/
abbrev RealBilinearField (Y : ComplexManifold.{u}) :=
  Y.carrier → (Y.model →ₗ[ℝ] (Y.model →ₗ[ℝ] ℝ))

/-- Evaluate the pullback of a real two-form on constant coordinate
vectors, using the differential of the parametrization. -/
def pullCoefficient (Y : ComplexManifold.{u}) (form : RealBilinearField Y)
    (φ : Y.model → Y.carrier) (v w z : Y.model) : ℝ :=
  let d := mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) φ z
  form (φ z) (d v) (d w)

/-- The real two-form description of a Kähler metric. Alternation and
invariance under the complex structure make form(v,Iw) symmetric.
Positivity makes it a Riemannian metric. The last equation is the
exterior derivative on three constant coordinate vector fields. -/
structure IsKahlerForm (Y : ComplexManifold.{u})
    (form : RealBilinearField Y) : Prop where
  alternating (y : Y.carrier) (v : Y.model) : form y v v = 0
  type11 (y : Y.carrier) (v w : Y.model) :
    form y (Complex.I • v) (Complex.I • w) = form y v w
  positive (y : Y.carrier) (v : Y.model) :
    v ≠ 0 → 0 < form y v (Complex.I • v)
  smooth {U : Set Y.model} (hU : IsOpen U) (φ : Y.model → Y.carrier)
    (hφ : MDifferentiableOn 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) φ U)
    (v w : Y.model) : ContDiffOn ℝ ∞ (pullCoefficient Y form φ v w) U
  closed {U : Set Y.model} (hU : IsOpen U) (φ : Y.model → Y.carrier)
    (hφ : MDifferentiableOn 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) φ U)
    (z : Y.model) (hz : z ∈ U) (a v w : Y.model) :
    fderiv ℝ (pullCoefficient Y form φ v w) z a +
    fderiv ℝ (pullCoefficient Y form φ w a) z v +
    fderiv ℝ (pullCoefficient Y form φ a v) z w = 0

/-- The stabilizer consists precisely of elements whose inverse
biholomorphism pulls the form back to itself, including the differential
on both arguments. -/
def isometrySet (Y : ComplexManifold.{u}) {H : Type u} [Group H]
    (j : H →* CategoryTheory.Aut Y) (form : RealBilinearField Y) : Set H :=
  {g | ∀ (y : Y.carrier) (v w : Y.model),
    let f := (j (g⁻¹)).asIso.hom.toFun
    let d := mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) f y
    form (f y) (d v) (d w) = form y v w}

abbrev EndN (n : ℕ) := Module.End ℂ (Fin n → ℂ)

abbrev Entry (n : ℕ) := Bool × Fin n × Fin n

/-- Affine matrix coordinates including the inverse. A monoid
homomorphism from a group takes values in invertible endomorphisms. -/
def matrixCoords {H : Type u} [Group H] {n : ℕ}
    (a : H →* EndN n) (g : H) (p : Entry n) : ℂ :=
  a (if p.1 = true then g else g⁻¹)
    (fun k : Fin n => if k = p.2.2 then (1 : ℂ) else 0) p.2.1

section LinearTests

variable (G : ComplexManifold.{u}) [Group G.carrier]

/-- Holomorphicity of a finite-dimensional representation in matrix
coordinates. -/
def IsHolomorphicRep {n : ℕ} (a : G.carrier →* EndN n) : Prop :=
  ∀ i : Entry n, MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,ℂ)
    (fun g : G.carrier => matrixCoords a g i)

/-- The representative-function description of the Zariski closure.
For a complex reductive group the regular functions are generated by
matrix coefficients of finite-dimensional holomorphic representations.
Finite lists of representations can be combined by direct sum. Testing
all such representations avoids choosing a particular faithful embedding.
The polynomials have complex coefficients and include inverse entries. -/
def zariskiClosure (A : Set G.carrier) : Set G.carrier :=
  {g | ∀ (n : ℕ) (a : G.carrier →* EndN n), IsHolomorphicRep G a →
    ∀ p : MvPolynomial (Entry n) ℂ,
      (∀ h ∈ A, MvPolynomial.eval (matrixCoords a h) p = 0) →
      MvPolynomial.eval (matrixCoords a g) p = 0}

def IsZariskiClosed (A : Set G.carrier) : Prop :=
  zariskiClosure G A = A

theorem subset_zariskiClosure (A : Set G.carrier) :
    A ⊆ zariskiClosure G A := by
  intro g hg n a ha p hp
  exact hp g hg

theorem zariskiClosure_closed (A : Set G.carrier) :
    IsZariskiClosed G (zariskiClosure G A) := by
  unfold IsZariskiClosed
  apply Set.ext
  intro g
  constructor
  · intro hg n a ha p hp
    exact hg n a ha p (fun x hx => hx n a ha p hp)
  · intro hg n a ha p hp
    exact hp g hg

/-- Connectedness for a closed algebraic subset in the Zariski topology. -/
def IsConnectedAlgebraic (A : Set G.carrier) : Prop :=
  A.Nonempty ∧ IsZariskiClosed G A ∧
    ∀ C D : Set G.carrier, IsZariskiClosed G C → IsZariskiClosed G D →
      C ∪ D = A → C ∩ D = ∅ → C = ∅ ∨ D = ∅

/-- Unipotence in every finite-dimensional holomorphic representation. -/
def IsUnipotentElement (g : G.carrier) : Prop :=
  ∀ (n : ℕ) (a : G.carrier →* EndN n), IsHolomorphicRep G a →
    ∃ m : ℕ, 0 < m ∧ (a g - 1) ^ m = 0

/-- Reductivity over the complex numbers means triviality of the
connected normal unipotent algebraic radical. This criterion permits
disconnected algebraic subgroups, as required for monodromy closures.
For the ambient group it also excludes a common nontrivial kernel of
all matrix coefficients, which would be a closed normal subgroup with
indiscrete induced Zariski topology and identity matrices throughout. -/
def IsReductiveSubgroup (Z : Set G.carrier) : Prop :=
  IsZariskiClosed G Z ∧
  ∃ L : Subgroup G.carrier, (L : Set G.carrier) = Z ∧
    ∀ U : Subgroup G.carrier, U ≤ L →
      IsConnectedAlgebraic G (U : Set G.carrier) →
      (∀ g ∈ L, ∀ h ∈ U, g * h * g⁻¹ ∈ U) →
      (∀ h ∈ U, IsUnipotentElement G h) →
      ∀ h ∈ U, h = 1

/-- The real tangent space of a compact subgroup at the identity,
expressed by velocities of curves in that subgroup in a complex chart. -/
def LieVelocity (K : Subgroup G.carrier) (v : G.model) : Prop :=
  ∃ c : ℝ → G.carrier, c 0 = 1 ∧ ContinuousAt c 0 ∧
    (∀ t : ℝ, c t ∈ K) ∧
    HasDerivAt (fun t : ℝ => chartAt G.model (1 : G.carrier) (c t)) v 0

/-- Compactness and the real direct sum Lie(G) = Lie(K) ⊕ i Lie(K).
The complex chart identifies the ambient tangent space with G.model. -/
def IsCompactRealForm (K : Subgroup G.carrier) : Prop :=
  IsCompact (K : Set G.carrier) ∧
    ∀ v : G.model, ∃! p : G.model × G.model,
      LieVelocity G K p.1 ∧ LieVelocity G K p.2 ∧
      v = p.1 + Complex.I • p.2

end LinearTests

/-- The compact-open topology on biholomorphic automorphisms. -/
abbrev autCompactOpen (Y : ComplexManifold.{u}) :
    TopologicalSpace (CategoryTheory.Aut Y) :=
  TopologicalSpace.generateFrom
    {U : Set (CategoryTheory.Aut Y) |
      ∃ C V : Set Y.carrier, IsCompact C ∧ IsOpen V ∧
        U = {f : CategoryTheory.Aut Y | ∀ y ∈ C, f.asIso.hom.toFun y ∈ V}}

def IsClosedAutEmbedding (Y : ComplexManifold.{u}) {H : Type u}
    [Group H] [TopologicalSpace H] (j : H →* CategoryTheory.Aut Y) : Prop :=
  letI : TopologicalSpace (CategoryTheory.Aut Y) := autCompactOpen Y
  Topology.IsClosedEmbedding (fun g : H => j g)

/-- The model metric assumption immediately before Definition 1.10.
The connected complex Lie group acts through its specified closed
inclusion in Aut(Y). The subgroup K is exactly the metric stabilizer. -/
structure ModelMetricAssumption (Y G : ComplexManifold.{u})
    [Group G.carrier] (j : G.carrier →* CategoryTheory.Aut Y) : Prop where
  connected : ConnectedSpace G.carrier
  multiplication : MDifferentiable (𝓘(ℂ,G.model).prod 𝓘(ℂ,G.model))
    𝓘(ℂ,G.model) (fun p : G.carrier × G.carrier => p.1 * p.2)
  inversion : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model)
    (fun g : G.carrier => g⁻¹)
  reductive : IsReductiveSubgroup G Set.univ
  closedInAut : IsClosedAutEmbedding Y j
  jointHolomorphic : MDifferentiable (𝓘(ℂ,G.model).prod 𝓘(ℂ,Y.model))
    𝓘(ℂ,Y.model) (fun p : G.carrier × Y.carrier =>
      (j p.1).asIso.hom.toFun p.2)
  metric : ∃ form : RealBilinearField Y, IsKahlerForm Y form ∧
    ∃ K : Subgroup G.carrier, (K : Set G.carrier) = isometrySet Y j form ∧
      IsCompactRealForm G K

/-- A holonomy reduction to a group satisfying the model metric
assumption. The local system realizes horizontal transport of the
specified splitting. The automorphism group at the base point in the
fundamental groupoid is the fundamental group of the base. -/
structure KahlerReduction (D : FlatHolomorphicBundle S) (s : S.carrier) where
  localSystem : FundamentalGroupoid S.carrier ⥤ ComplexManifold.{u}
  fibers : ∀ t : S.carrier, FiberIdentification D t (localSystem.obj (.mk t))
  transports : IsTransport D localSystem fibers
  G : ComplexManifold.{u}
  [group : Group G.carrier]
  inclusion : G.carrier →* CategoryTheory.Aut (localSystem.obj (.mk s))
  modelMetric : ModelMetricAssumption (localSystem.obj (.mk s)) G inclusion
  rho : CategoryTheory.Aut (FundamentalGroupoid.mk s) →* G.carrier
  factors : inclusion.comp rho =
    CategoryTheory.Functor.mapAut (X := FundamentalGroupoid.mk s) localSystem

namespace KahlerReduction

variable {D : FlatHolomorphicBundle S} {s : S.carrier}

def holonomy (R : KahlerReduction D s) :
    CategoryTheory.Aut (FundamentalGroupoid.mk s) →*
      CategoryTheory.Aut (R.localSystem.obj (.mk s)) :=
  letI : Group R.G.carrier := R.group
  R.inclusion.comp R.rho

/-- The factorization identifies the action of every represented loop
with the actual horizontal endpoint relation on the base fiber. -/
theorem loop_iff (R : KahlerReduction D s)
    (a : CategoryTheory.Aut (FundamentalGroupoid.mk s)) (p : Path s s)
    (hp : a.asIso.hom = (show FundamentalGroupoid.mk s ⟶
      FundamentalGroupoid.mk s from ⟦p⟧))
    (y z : (R.localSystem.obj (.mk s)).carrier) :
    (R.holonomy a).asIso.hom.toFun y = z ↔
      D.Joins p ((R.fibers s).incl.toFun y) ((R.fibers s).incl.toFun z) := by
  have e : R.holonomy = CategoryTheory.Functor.mapAut
      (X := FundamentalGroupoid.mk s) R.localSystem := R.factors
  rw [e]
  change (R.localSystem.map a.asIso.hom).toFun y = z ↔ _
  rw [hp]
  exact R.transports s s p y z

/-- Surjectivity follows from nonemptiness of the total space on the
connected base. No extra surjectivity certificate is needed in the
holonomy reduction. -/
theorem surjective_iff_nonempty [ConnectedSpace S.carrier]
    (R : KahlerReduction D s) :
    Function.Surjective D.projection.toFun ↔ Nonempty D.total.carrier := by
  constructor
  · intro h
    obtain ⟨x, _⟩ := h s
    exact ⟨x⟩
  · rintro ⟨x⟩
    obtain ⟨y, _, _⟩ := (R.fibers (D.projection.toFun x)).fiber x rfl
    exact (surjective_iff_nonempty_fibers R.localSystem R.fibers).mpr
      (transport_nonempty (S := S) R.localSystem (D.projection.toFun x) ⟨y⟩)

/-- Under the empty-manifold convention of the underlying category,
the empty total space occurs exactly for the empty typical fiber. -/
theorem empty_total_iff_empty_fiber [ConnectedSpace S.carrier]
    (R : KahlerReduction D s) :
    IsEmpty D.total.carrier ↔ IsEmpty (R.localSystem.obj (.mk s)).carrier := by
  constructor
  · rintro ⟨h⟩
    exact ⟨fun y => h ((R.fibers s).incl.toFun y)⟩
  · rintro ⟨h⟩
    refine ⟨fun x => ?_⟩
    obtain ⟨w, hw⟩ := (R.surjective_iff_nonempty.mpr ⟨x⟩) s
    obtain ⟨y, _, _⟩ := (R.fibers s).fiber w hw
    exact h y

/-- Definition 1.10, second sentence, for the representation of a
specified reduction. Its image and its closure both lie in that same G. -/
def IsReductive (R : KahlerReduction D s) : Prop :=
  letI : Group R.G.carrier := R.group
  IsReductiveSubgroup R.G
    (zariskiClosure R.G
      (Set.range (fun a : CategoryTheory.Aut (FundamentalGroupoid.mk s) => R.rho a)))

end KahlerReduction

/-- Definition 1.10, first sentence. Completeness is explicit and the
choice of a qualifying holonomy group is existential. -/
def IsOfKahlerType [ConnectedSpace S.carrier] (D : FlatHolomorphicBundle S)
    (s : S.carrier) : Prop :=
  D.IsComplete ∧ Nonempty (KahlerReduction D s)

/-- Definition 1.10 in full. A single reduction witnesses the model
metric assumption, containment of holonomy, and reductivity of the
Zariski closure of the corresponding representation's image. -/
def ReductiveOfKahlerType [ConnectedSpace S.carrier]
    (D : FlatHolomorphicBundle S) (s : S.carrier) : Prop :=
  D.IsComplete ∧ ∃ R : KahlerReduction D s, R.IsReductive

theorem ReductiveOfKahlerType.toKahlerType [ConnectedSpace S.carrier]
    {D : FlatHolomorphicBundle S} {s : S.carrier}
    (h : ReductiveOfKahlerType D s) : IsOfKahlerType D s := by
  obtain ⟨hc, R, _⟩ := h
  exact ⟨hc, ⟨R⟩⟩

theorem IsOfKahlerType.surjective_iff_nonempty [ConnectedSpace S.carrier]
    {D : FlatHolomorphicBundle S} {s : S.carrier}
    (h : IsOfKahlerType D s) :
    Function.Surjective D.projection.toFun ↔ Nonempty D.total.carrier := by
  obtain ⟨R⟩ := h.2
  exact R.surjective_iff_nonempty

end ComplexFiberBundle.Geometry.FlatBundles.KahlerHolonomy

end