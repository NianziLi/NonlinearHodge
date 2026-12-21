import NonlinearBKNMorphism.Geometry.Correspondence.SaturatedDomain
import NonlinearBKNMorphism.Geometry.Correspondence.PathAxes
import NonlinearBKNMorphism.Geometry.Graphs.PreferredCover

/-!
# Saturated adapted coordinates over a compact fiber

Recenter the inverse base-adapted charts and rescale their vertical
axes. Properness gives a common domain with finitely many charts. Their
full derivatives intertwine the specified total complex structure, and
the vertical condition for the field calculus holds for any splitting.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global Filter Set ComplexCoordinates
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

universe u v w z j

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y} {J : TotalJ P}

local instance saturatedBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance saturatedRealBase : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local notation "E" => B × V
local notation "IR" => 𝓘(ℝ,B × V)
local notation "IC" => 𝓘(ℂ,B × V)

open Suspension.PathCover

private theorem centered_param (A : BaseCover J) (hA : A.toCover.Smooth)
    (s : S) (z : {z // P.f z = s}) :
    ∃ p : OpenPartialHomeomorph E X, p 0 = z.val ∧
      (∃ r : ℝ, 0 < r ∧ (productBall B V r : Set E) ⊆ p.source) ∧
      (∀ t ∈ p.source, P.f (p t) ∈ (chartAt B s).source ∧
        chartAt B s (P.f (p t)) = chartAt B s s + t.1) ∧
      ContMDiffOn IR IR ∞ p p.source ∧ ContMDiffOn IR IR ∞ p.symm p.target ∧
      ∀ t ∈ p.source, ∀ a : E, D E E p t (Complex.I • a) =
        J.endomorphism (p t) (D E E p t a) := by
  let c := A.atPoint z.val
  have hz : z.val ∈ c.e.source := A.mem z.val
  have hproj (y : X) (hy : y ∈ c.e.source) :
      P.f y ∈ (chartAt B s).source ∧ (c.e y).1 = chartAt B s (P.f y) := by
    have h := A.projects z.val y hy
    rw [z.property] at h
    exact h
  have hbase : (c.e z.val).1 = chartAt B s s :=
    (hproj _ hz).2.trans (congrArg (chartAt B s) z.property)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (c.e.open_target.mem_nhds (c.e.map_source hz))
  let e := Axes.adjust (c.e z.val).1 (c.e z.val).2 (r : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne')
  let p := e.toOpenPartialHomeomorph.trans c.e.symm
  have he : ContDiff ℂ ∞ e := Axes.forward _ _ _ _
  have he' : ContDiff ℂ ∞ e.symm := Axes.backward _ _ _ _
  have hd : ContMDiff IR IR ∞ e := (he.restrict_scalars ℝ).contMDiff
  have hd' : ContMDiff IR IR ∞ e.symm := (he'.restrict_scalars ℝ).contMDiff
  have hc := c.smooth_symm (hA z.val)
  refine ⟨p, ?_, ⟨r,hr,?_⟩, ?_, ?_, ?_, ?_⟩
  · have he₀ : e 0 = c.e z.val := by
      change ((c.e z.val).1 + 0,(c.e z.val).2 + (r : ℂ) • (0 : V)) = _
      simp
    exact (congrArg c.e.symm he₀).trans (c.e.left_inv hz)
  · intro t ht
    refine ⟨mem_univ _,hsub ?_⟩
    change ((c.e z.val).1 + t.1,(c.e z.val).2 + (r : ℂ) • t.2) ∈ Metric.ball (c.e z.val) r
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    have h₁ : ‖t.1‖ < r := by simpa [Metric.mem_ball] using ht.1
    have h₂ : ‖t.2‖ < 1 := by simpa [Metric.mem_ball] using ht.2
    simp only [dist_eq_norm,add_sub_cancel_left,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact ⟨h₁,mul_lt_of_lt_one_right hr h₂⟩
  · intro t ht
    have ht' : e t ∈ c.e.target := ht.2
    obtain ⟨h₁,h₂⟩ := hproj _ (c.e.map_target ht')
    refine ⟨h₁,h₂.symm.trans ?_⟩
    rw [c.e.right_inv ht']
    exact congrArg (fun b => b + t.1) hbase
  · exact hc.comp hd.contMDiffOn (fun _ h => h.2)
  · exact hd'.comp_contMDiffOn ((hA z.val).mono fun _ h => h.1)
  intro t ht a
  have ht' : e t ∈ c.e.target := ht.2
  have h₁ := (hd t).mdifferentiableAt (by simp)
  have h₂ := (c.inverse _ ht').mdifferentiableAt one_ne_zero
  have hI : realD E E e t (Complex.I • a) = Complex.I • realD E E e t a :=
    Subfibrations.complexJ_mfderiv ((he.contMDiff t).mdifferentiableAt (by simp)) h₁ a
  change realD E E (c.e.symm ∘ e) t (Complex.I • a) =
    J.endomorphism (c.e.symm (e t)) (realD E E (c.e.symm ∘ e) t a)
  rw [realD_comp t h₂ h₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hI, c.cr_inv ht']

omit [T2Space S] [SecondCountableTopology S] in
private theorem axis_eq (s : S) (v : B) : axisCoord s v = v :=
  DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,B)) (x := s)) v

/-- For a family with the projection equation, the full CR equation of
any compatible total structure implies vertical compatibility with the
one induced by an arbitrary real lift. -/
theorem vertical_of_complex {ι : Type j} {U : Opens E} (H : RealConnection B V P.f)
    (s : S) (c : ChartFamily E X U ι)
    (region : ∀ y, c.Covers y → P.f y ∈ (chartAt B s).source)
    (adapt : ∀ i t, t ∈ U → (chartAt B s) (P.f (c.p i t)) =
      (chartAt B s) s + axisCoord s t.1)
    (hol : ∀ i t, t ∈ U → ∀ a : E, D E E (c.p i) t (Complex.I • a) =
      J.endomorphism (c.p i t) (D E E (c.p i) t a))
    (i : ι) (t : E) (ht : t ∈ U) (v : V) :
    D E E (c.p i) t (0,Complex.I • v) =
      (inducedJ P H).J (c.p i t) (D E E (c.p i) t (0,v)) := by
  let k := chartAt B s
  let y := c.p i t
  let w := D E E (c.p i) t (0,v)
  have hy : P.f y ∈ k.source := region _ (c.covers i ht)
  have hp := GeometricData.push_projection (P := P) H s c region adapt i t ht w
  unfold w at hp
  rw [c.dq_dp ht i,axis_eq] at hp
  have hv : w ∈ verticalSpace B V P.f y := by
    have hk := mdifferentiable_chart (I := 𝓘(ℝ,B)) s
    have h := realD_left_inv k hy (hk.mdifferentiableAt hy)
      (hk.symm.mdifferentiableAt (k.map_source hy))
    apply h.injective
    rw [map_zero]
    exact hp
  let u : verticalSpace B V P.f y := ⟨w,hv⟩
  have h := hol i t ht (0,v)
  rw [show Complex.I • ((0,v) : E) = (0,Complex.I • v) from Prod.ext (smul_zero _) rfl] at h
  exact h.trans ((J.vertical y u).trans ((inducedJ P H).vertical y u).symm)

/-- A product of a small base ball with the unit fiber ball works
simultaneously for finitely many adapted charts and an entire open
neighborhood of the central fiber. -/
theorem adapted_of_proper_complex (A : BaseCover J) (hA : A.toCover.Smooth)
    (hp : IsProperMap P.f) (H : RealConnection B V P.f) (x : X) :
    ∃ (n : ℕ) (r : ℝ), 0 < r ∧
      ∃ q : AdaptedCoordinates (P := P) H x (productBall B V r) (Fin n),
        (∀ i t, t ∈ productBall B V r → ∀ a : E,
          D E E (q.charts.p i) t (Complex.I • a) =
            J.endomorphism (q.charts.p i t) (D E E (q.charts.p i) t a)) ∧
        (∀ y, q.charts.Covers y ↔ P.f y ∈ (chartAt B (P.f x)).source ∧
          chartAt B (P.f x) (P.f y) - chartAt B (P.f x) (P.f x) ∈ Metric.ball 0 r) := by
  let s := P.f x
  choose p h0 hm hproj hfor hinv hcr using centered_param A hA s
  obtain ⟨n,r,i,hr,hmem,hcov⟩ := finite_saturated_domain hp s p h0 hm hproj
  let U := productBall B V r
  let c : ChartFamily E X U (Fin n) :=
    { p := fun j => p (i j)
      mem := hmem
      smooth := fun j => hfor (i j)
      smooth_inv := fun j => hinv (i j) }
  have hcov' (y : X) : c.Covers y ↔ P.f y ∈ (chartAt B s).source ∧
      chartAt B s (P.f y) - chartAt B s s ∈ Metric.ball 0 r := hcov y
  have hadapt (j : Fin n) (t : E) (ht : t ∈ U) :
      chartAt B s (P.f (c.p j t)) = chartAt B s s + axisCoord s t.1 := by
    rw [axis_eq]
    exact (hproj (i j) t (hmem j ht)).2
  have hregion (y : X) (hy : c.Covers y) : P.f y ∈ (chartAt B s).source :=
    ((hcov' y).mp hy).1
  have hhol (j : Fin n) (t : E) (ht : t ∈ U) (a : E) :
      D E E (c.p j) t (Complex.I • a) =
        J.endomorphism (c.p j t) (D E E (c.p j) t a) := hcr (i j) t (hmem j ht) a
  have hcenter : c.Covers x := (hcov' x).mpr
    ⟨mem_chart_source _ _, by simpa [s] using (Metric.mem_ball_self (x := (0 : B)) hr)⟩
  have hsat (y : X) (hy : c.Covers y) (z : X) (he : P.f z = P.f y) : c.Covers z := by
    rw [hcov', he]
    exact (hcov' y).mp hy
  let q : AdaptedCoordinates (P := P) H x U (Fin n) :=
    ⟨c,hcenter,hregion,hsat,hadapt,vertical_of_complex (J := J) H s c hregion hadapt hhol⟩
  exact ⟨n,r,hr,q,hhol,hcov'⟩

theorem adapted_of_proper (A : BaseCover J) (hA : A.toCover.Smooth)
    (hp : IsProperMap P.f) (H : RealConnection B V P.f) (x : X) :
    ∃ (n : ℕ) (r : ℝ), 0 < r ∧
      Nonempty (AdaptedCoordinates (P := P) H x (productBall B V r) (Fin n)) := by
  obtain ⟨n,r,hr,q,_⟩ := adapted_of_proper_complex A hA hp H x
  exact ⟨n,r,hr,⟨q⟩⟩

/-- A single choice of families at every point, in the universe of
finite sets. -/
theorem adapted_of_compact_fiber [CompactSpace Y]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    {C : Cover J.endomorphism F} (hC : C.Smooth) (H : RealConnection B V P.f) :
    ∃ (U : X → Opens E) (n : X → ℕ),
      Nonempty ((x : X) → AdaptedCoordinates (P := P) H x (U x) (Fin (n x))) := by
  let _ : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  obtain ⟨A,ha⟩ := baseCover_exists C
  choose n r _ hq using adapted_of_proper A (ha hC) (proper_of_compact P) H
  exact ⟨fun x => productBall B V (r x),n,⟨fun x => Classical.choice (hq x)⟩⟩

/-- For an ordinary holomorphic projection the original complex charts
supply the required total atlas. -/
theorem adapted_of_holomorphic_fiber [CompactSpace Y] [IsManifold IC 1 X]
    (hf : MDifferentiable IC 𝓘(ℂ,B) P.f)
    (hv : ∀ x (v : verticalSpace B V P.f x),
      (P.J x v).val = Complex.I • (show E from v.val)) (H : RealConnection B V P.f) :
    ∃ (U : X → Opens E) (n : X → ℕ),
      Nonempty ((x : X) → AdaptedCoordinates (P := P) H x (U x) (Fin (n x))) := by
  let _ : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  exact adapted_of_compact_fiber (preferredCover_smooth (holomorphicJ P hf hv)
    (fun _ _ => rfl)) H

end NonlinearBKNMorphism.Graphs.Hamiltonian
