import ComplexFiberBundle.Geometry.HodgeVariation.HiggsCentralCoefficients
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsAmbientExtension

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
set_option maxHeartbeats 2400000

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open Metric
open scoped Classical

variable {j : CurveAtlas S κ} {k : κ} {i : ι}

open ComplexFiberBundle.Geometry.HodgeVariation.HiggsEquation
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHilbert
open Hilbert

variable {δ : Type*} {l : CurveAtlas S δ} {ρ : δ → κ} {n : ℕ}
  [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
  [T2Space S] [CompactSpace S]
  (pr : Principal A D H) (hc : ComplexSemisimple H e)
  (hu : fixedPair A H e F u) (R : Refines j l ρ) (U : FramedAtlas A l H u)
  (B : Module.Basis (Fin n) ℂ Z) {s : Finset (Disc l)} (hs : Covers s)
  (D₀ : Samples l) (ξ : RealTangent j) (w : Fiber F A j.e H e)
  (r : Subtype (stablePair A j.e H e F)) (hr : Quot.mk _ r = w.val)

def Refines.quadraticPull (R : Refines j l ρ) (q : quadratic j) : quadratic l := by
  let f := fun i z => if z ∈ (l.e i).target then q.val (ρ i) z else 0
  refine ⟨f,fun i z hz => by simp [f,hz],?_,?_⟩
  · intro i z hz
    apply (q.property.2.1 _ _ (R.target i hz)).congr_of_eventuallyEq
    filter_upwards [(l.e i).open_target.mem_nhds hz] with y hy
    simp [f,hy]
  · intro i k x hi hk
    rw [show f i (l.e i x) = q.val (ρ i) (l.e i x) by
      simp [f,(l.e i).map_source hi],
      show f k (l.e k x) = q.val (ρ k) (l.e k x) by
        simp [f,(l.e k).map_source hk],R.eq i,R.eq k,R.jac]
    exact q.property.2.2 _ _ _ (R.source i hi) (R.source k hk)

omit [T2Space S] [CompactSpace S] in
theorem Refines.quadraticPull_eval (q : quadratic j) (i : δ) (z : ℂ)
    (hz : z ∈ (l.e i).target) : (R.quadraticPull q).val i z = q.val (ρ i) z := by
  simp [quadraticPull,hz]

/-- The increment of a true Higgs field in the central smooth frames.
We allow every first entry because the square only uses the second entry. -/
def displacement (β : letI := hc.chartRing
    letI := hc.chartAlgebra
    forms (U.asPrincipal pr hc B).adjoint star)
    (hu : fixedPair A H e F u) (R : Refines j l ρ) (w : Fiber F A j.e H e)
    (r : Subtype (stablePair A j.e H e F)) (hr : Quot.mk _ r = w.val) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    smoothPairs (U.asPrincipal pr hc B) := by
  letI := hc.chartRing
  letI := hc.chartAlgebra
  let f := U.asSection pr hc hu R w r hr B
  let g := U.asPair pr hc hu B
  exact ⟨(β.val,f.val-g.phi),β.property,
    (forms (U.asPrincipal pr hc B).adjoint id).sub_mem f.property (form_iff_mem.mp g.form)⟩

include hu R w hr in
theorem extension_actual {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    let P₀ := U.asPrincipal pr hc B
    let H₀ := U.asPair pr hc hu B
    ∀ (T : Evaluations P₀ V), ∀ β : forms P₀.adjoint star,
    extension H₀ T D₀ (R.tangent ξ)
      (T.incl (displacement pr hc U B β hu R w r hr)) = fiberHamiltonian pr hc ξ w := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  intro P₀ H₀ T β
  let v := displacement pr hc U B β hu R w r hr
  let Q := fiberQuadratic (j := j) pr hc w
  have h : (fun z : D₀.points => sq H₀ T D₀.i z.val.val (T.incl v)) =
      fun z : D₀.points => (R.quadraticPull Q).val D₀.i z.val.val := by
    funext z
    let i := D₀.i
    let x := z.val.val
    have hz : x ∈ (l.e i).target := D₀.inside z.val.property
    rw [sq_embed,R.quadraticPull_eval Q i x hz]
    have he : field H₀ v i x = U.coeff r.val i x := by
      change H₀.phi i x + (U.coeff r.val i x - H₀.phi i x) = _
      abel
    rw [he]
    obtain ⟨t,ht⟩ := A.cover (U.σ i x)
    rw [U.coeff_eval pr hc R w r hr hz ht]
    exact (fixed_lift_square (j := j) pr hc w r hr
      ((U.frame i x hz).original R) ht).symm
  change extension H₀ T D₀ (R.tangent ξ)
    (T.incl v) = _
  rw [extension,h,D₀.integrate_eval,R.integral ξ (R.quadraticPull_eval Q)]
  rfl

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
