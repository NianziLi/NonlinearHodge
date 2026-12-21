import NonlinearBKNMorphism.Geometry.Correspondence.ChartMorphism
import NonlinearBKNMorphism.Cohomology.Sections.ClosedPowerOfClosed

/-!
# Kähler metrics for the source of the morphism correspondence

We add a large multiple of a Kähler form from the base to a closed
inducing form. The complex structure on the total space is the one
defined by the connection splitting. Its integrability is not needed
for positivity or for closedness of the powers.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections Bochner SmoothMorphism
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {Ω : Subfibrations.TwoForm (B × V) X} {η : Subfibrations.TwoForm B S}

open Coupling.Global Subfibrations
namespace Thurston

/-- The almost complex structure on the tangent bundle defined by the splitting. -/
def split (H : RealConnection B V P.f) : AlmostComplex (B × V) X where
  J := (inducedJ P H).J
  sq := (inducedJ P H).square

variable [FiniteDimensional ℝ B]

theorem continuous_eval (hΩ : SmoothTwo Ω) : Continuous (diagonal (split H) Ω) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact (continuousForm_of_smooth hΩ).eval
    (p := fun z : TangentBundle 𝓘(ℝ,B × V) X => z.1)
    (v := fun z => z.2) (w := fun z => (inducedJ P H).J z.1 z.2) (x := t)
    continuousAt_id (continuous_inducedJ P H).continuousAt


theorem positive [CompactSpace X]
    (ind : Induces g H (fun x => bilinear (Global.val Ω x)))
    (s : SmoothTwo Ω) (ht : TypeEleven (split H) Ω)
    (b : Subfibrations.Hermitian (baseComplex B S) η) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ≥ r,
      Subfibrations.Hermitian (split H) (Ω + t • pullTwo (B × V) P.f η) := by
  let U := pullTwo (B × V) P.f η
  have ph : PseudoHolomorphic (split H) (baseComplex B S) P.f := (inducedJ P H).base
  have q : SmoothTwo U := SmoothTwo.pull P.smooth b.1
  have pos (z : TangentBundle 𝓘(ℝ,B × V) X)
      (hd : bundleD (B := B) (V := V) P.f z.1 z.2 ≠ 0) :
      0 < diagonal (split H) U z := by
    unfold U
    rw [diagonal_pull ph, Function.comp_apply]
    exact b.2.2 _ hd
  have bn (z : TangentBundle 𝓘(ℝ,B × V) X) : 0 ≤ diagonal (split H) U z := by
    by_cases hz : bundleD (B := B) (V := V) P.f z.1 z.2 = 0
    · unfold U
      rw [diagonal_pull ph, Function.comp_apply]
      change 0 ≤ η (P.f z.1) ![bundleD (B := B) (V := V) P.f z.1 z.2,_]
      rw [hz]
      exact le_of_eq ((η _).map_coord_zero (0 : Fin 2) rfl).symm
    exact (pos z hz).le
  have ap (z : TangentBundle 𝓘(ℝ,B × V) X) (hz : z.2 ≠ 0)
      (he : diagonal (split H) U z = 0) : 0 < diagonal (split H) Ω z := by
    let v : verticalSpace B V P.f z.1 :=
      ⟨z.2,Classical.byContradiction fun hd => (pos z hd).ne' he⟩
    have hv : v ≠ 0 := fun eq => hz (congrArg Subtype.val eq)
    change 0 < bilinear (Global.val Ω z.1) v.val ((inducedJ P H).J z.1 v.val)
    rw [(inducedJ P H).vertical]
    apply lt_of_lt_of_eq _ (ind.restricts z.1 v (P.J z.1 v)).symm
    exact (g.kahler (P.f z.1) ⟨z.1,rfl⟩).1 v hv
  obtain ⟨r,hr,h⟩ := positiveOnBundle _ _ (continuous_eval (H := H) s)
    (continuous_eval (H := H) q) (diagonal_smul _ _) (diagonal_smul _ _) bn ap
  exact ⟨r,hr,fun t h' => ⟨s.addScaled q t,ht.addScaled (b.2.1.pull ph) t,h t h'⟩⟩


/-- Hermitian convention with the second argument complex linear. -/
def fromPositive (hΩ : Subfibrations.Hermitian (split H) Ω)
    (x : X) : Graphs.Hermitian _ ((inducedJ P H).J x) :=
  let w : RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ := bilinear (Global.val Ω x)
  let J := (inducedJ P H).J x
  { form := LinearMap.mk₂ ℝ (fun a b => (w a (J b) : ℂ) + (w a b : ℂ) * Complex.I)
      (by intros; simp; ring) (by intros; simp; ring)
      (by intros; simp; ring) (by intros; simp; ring)
    linear_I := by
      intro a b
      have sq : J ((inducedJ P H).J x b) = -b := (inducedJ P H).square _ _
      simp only [LinearMap.mk₂_apply, sq, map_neg, Complex.ofReal_neg]
      rw [mul_add, mul_left_comm Complex.I _ Complex.I, Complex.I_mul_I]
      ring
    symm := by
      intro a b
      have sq : J (J a) = -a := (inducedJ P H).square _ _
      have he : w (J (J a)) (J b) = w (J a) b := hΩ.2.1 x (J a) b
      have hf : w (J a) b = -w b (J a) := swap_two (Global.val Ω x) _ _
      rw [sq,map_neg,LinearMap.neg_apply,hf] at he
      have h' : w a b = -w b a := swap_two (Global.val Ω x) _ _
      simp only [LinearMap.mk₂_apply, neg_inj.mp he, h', star_add, star_mul, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
      ring
    pos := by
      intro a ha
      have h : 0 < w a (J a) := hΩ.2.2 ⟨x,a⟩ ha
      simpa using h }

theorem fundamental_fromPositive (hΩ : Subfibrations.Hermitian (split H) Ω) :
    SourcePower.fundamental H (fromPositive hΩ) = Ω := by
  funext x
  change Global.val (SourcePower.fundamental H (fromPositive hΩ)) x = Global.val Ω x
  apply two_ext
  intro a b
  rw [SourcePower.fundamental_apply]
  let w : RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ := bilinear (Global.val Ω x)
  change ((w a ((inducedJ P H).J x b) : ℂ) + (w a b : ℂ) * Complex.I).im = w a b
  simp


/-- The data used to compute a degree with the induced complex structure. -/
structure Metric (H : RealConnection B V P.f) where
  h : (x : X) → Graphs.Hermitian _ ((inducedJ P H).J x)
  reg : SourcePower.Regular H h
  closed : ClosedTwo (SourcePower.fundamental H h)

theorem Metric.power (M : Metric H) (m : ℕ) :
    ClosedPowerOn (SourcePower.fundamental H M.h) m :=
  closedPowerOn_of_closed ((SourcePower.regular_iff_smooth H M.h).mp M.reg) M.closed m

/-- A whole ray of source metrics. Their fundamental forms are specified,
so choices of scale are visible to the degree construction. -/
theorem exists_metric [CompactSpace X]
    (ind : Induces g H (fun x => bilinear (Global.val Ω x)))
    (s : SmoothTwo Ω) (cl : ClosedTwo Ω) (ht : TypeEleven (split H) Ω)
    (b : Subfibrations.Hermitian (baseComplex B S) η) (d : ClosedTwo η) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ≥ r, ∃ M : Metric H,
      SourcePower.fundamental H M.h = Ω + t • pullTwo (B × V) P.f η := by
  obtain ⟨r,hr,h⟩ := positive ind s ht b
  refine ⟨r,hr,fun t ht' => ?_⟩
  let Z := h t ht'
  have he := fundamental_fromPositive Z
  have hs := (SourcePower.regular_iff_smooth H (fromPositive Z)).mpr (he.symm ▸ Z.1)
  have hc : ClosedTwo (Ω + t • pullTwo (B × V) P.f η) :=
    cl.addScaled (ClosedTwo.pull P.smooth d) s (SmoothTwo.pull P.smooth b.1) t
  exact ⟨⟨fromPositive Z,hs,he.symm ▸ hc⟩,he⟩


/-- Choose a metric from the ray. -/
def metric [CompactSpace X]
    (ind : Induces g H (fun x => bilinear (Global.val Ω x)))
    (s : SmoothTwo Ω) (cl : ClosedTwo Ω) (ht : TypeEleven (split H) Ω)
    (b : Subfibrations.Hermitian (baseComplex B S) η) (d : ClosedTwo η) : Metric H :=
  let e := exists_metric ind s cl ht b d
  (e.choose_spec.2 e.choose le_rfl).choose

end Thurston
end NonlinearBKNMorphism.Graphs.Hamiltonian

