import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleFiberComparison
import ComplexFiberBundle.Geometry.ComplexBundles.Splittings

/-! # The Gauss–Manin lift in an actual marked product -/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

variable {E B V X S Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y]
  {f : X → S} {n : WithTop ℕ∞}

local notation "IX" => 𝓘(ℝ,E)
local notation "IB" => 𝓘(ℝ,B)
local notation "IP" => ModelWithCorners.prod IB 𝓘(ℝ,V)

/-- The section keeping the marked Betti point fixed. -/
def markedBaseSection (mark : Diffeomorph IX IP X (S × Y) n) (x : X) (s : S) : X := mark.symm (s,(mark x).2)

theorem markedBaseSection_through (mark : Diffeomorph IX IP X (S × Y) n) (over : ∀ z, (mark z).1 = f z) (x : X) :
    markedBaseSection mark x (f x) = x := by
  change mark.symm (f x,(mark x).2) = x
  rw [← over,Prod.eta,mark.symm_apply_apply]

theorem markedBaseSection_projects (mark : Diffeomorph IX IP X (S × Y) n) (over : ∀ z, (mark z).1 = f z) (x : X) :
    f ∘ markedBaseSection mark x = id := by
  funext s
  change f (mark.symm (s,(mark x).2)) = s
  rw [← over,mark.apply_symm_apply]

theorem markedBaseSection_mdifferentiableAt (mark : Diffeomorph IX IP X (S × Y) n) (hn : 1 ≤ n) (x : X) (s : S) :
    MDifferentiableAt IB IX (markedBaseSection mark x) s :=
  (mark.symm.mdifferentiable (zero_lt_one.trans_le hn).ne' (s,(mark x).2)).comp s (mdifferentiableAt_id.prodMk mdifferentiableAt_const)

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]

/-- The actual real Gauss–Manin lift, pulled back from the marked
product and expressed in the real tangent sequence of the Dolbeault
projection. -/
def markedGaussManinLift (mark : Diffeomorph IX IP X (S × Y) n) (hn : 1 ≤ n) (over : ∀ z, (mark z).1 = f z) (x : X)
    (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x) :
    Splittings.Splitting ((TangentSequence.projection (E := E) (B := B) f x).restrictScalars ℝ) := by
  let sec := markedBaseSection mark x
  have hx : sec (f x) = x := markedBaseSection_through mark over x
  have hd := markedBaseSection_mdifferentiableAt mark hn x (f x)
  have hfReal := ChernConnection.mfderiv_real_of_holomorphic hf
  have eq : (f ∘ sec : S → S) = id := markedBaseSection_projects mark over x
  let ds : B →L[ℝ] E := mfderiv IB IX sec (f x)
  refine ⟨{ toFun := ds, map_add' := ds.map_add, map_smul' := ?_ },fun b => ?_⟩
  · intro r b
    let u : B := b
    change ds ((r : ℂ) • u) = (r : ℂ) • ds u
    calc
      _ = ds (r • u) := congrArg ds (RCLike.real_smul_eq_coe_smul (K := ℂ) r u).symm
      _ = r • ds u := ds.map_smul r u
      _ = _ := RCLike.real_smul_eq_coe_smul (K := ℂ) r (ds u)
  ·
    have comp := mfderiv_comp_apply_of_eq (f x) hfReal.mdifferentiableAt hd hx b
    rw [eq,mfderiv_id,hfReal.mfderiv] at comp
    exact comp.symm

/-- The actual derivative of the marking preserves the base component. -/
theorem markedDerivative_projects
    (mark : Diffeomorph IX IP X (S × Y) n) (hn : 1 ≤ n)
    (over : ∀ z, (mark z).1 = f z) (x : X)
    (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x) (u : E) :
    (mfderiv IX IP mark x u).1 = TangentSequence.projection (E := E) (B := B) f x u := by
  have eq : (Prod.fst ∘ mark : X → S) = f := funext over
  have comp := mfderiv_comp_apply x mdifferentiableAt_fst (mark.mdifferentiable (zero_lt_one.trans_le hn).ne' x) u
  rw [eq,mfderiv_fst,(ChernConnection.mfderiv_real_of_holomorphic hf).mfderiv] at comp
  exact comp.symm

/-- The lift differentiates to the unchanged base tangent and to zero
in the Betti factor. -/
theorem markedGaussManinLift_coordinates
    (mark : Diffeomorph IX IP X (S × Y) n)
    (hn : 1 ≤ n) (over : ∀ z, (mark z).1 = f z) (x : X)
    (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x) (v : B) :
    mfderiv IX IP mark x ((markedGaussManinLift mark hn over x hf).val v) = (v,0) := by
  have comp := mfderiv_comp_apply_of_eq (f x) (mark.mdifferentiable (zero_lt_one.trans_le hn).ne' x)
    (markedBaseSection_mdifferentiableAt mark hn x (f x))
    (markedBaseSection_through mark over x) v
  have eq : (mark ∘ markedBaseSection mark x : S → S × Y) = fun s => (s,(mark x).2) := by
    funext s
    exact mark.apply_symm_apply _
  rw [eq,mfderiv_prod_left] at comp
  exact comp.symm

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
/-- The derivative of a diffeomorphism to the marked product is invertible. -/
theorem markedDerivative_bijective (mark : Diffeomorph IX IP X (S × Y) n) (hn : 1 ≤ n) (x : X) :
    Function.Bijective (mfderiv IX IP mark x) := by
  letI : ChartedSpace (B × V) (S × Y) := inferInstanceAs (ChartedSpace (ModelProd B V) (S × Y))
  let e : Diffeomorph IX 𝓘(ℝ,B × V) X (S × Y) n :=
    ⟨mark.toEquiv,by rw [modelWithCornersSelf_prod]; exact mark.contMDiff,
      by rw [modelWithCornersSelf_prod]; exact mark.symm.contMDiff⟩
  have h : Function.Bijective (mfderiv IX 𝓘(ℝ,B × V) (mark : X → S × Y) x) :=
    bijective_mfderiv_of_diffeomorph hn e x
  simpa only [modelWithCornersSelf_prod] using! h

/-- The marked horizontal lift is uniquely characterized by its base
component and its stationary Betti component. -/
theorem eq_markedGaussManinLift_of_coordinates
    (mark : Diffeomorph IX IP X (S × Y) n)
    (hn : 1 ≤ n) (over : ∀ z, (mark z).1 = f z) (x : X)
    (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x) {v : B} {u : E}
    (h : mfderiv IX IP mark x u = (v,0)) :
    u = (markedGaussManinLift mark hn over x hf).val v :=
  (markedDerivative_bijective mark hn x).injective
    (h.trans (markedGaussManinLift_coordinates mark hn over x hf v).symm)

variable {V' Y' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [TopologicalSpace Y'] [ChartedSpace V' Y']

/-- A transition between markings which depends only on the Betti
point preserves the marked sections and hence the lift. -/
theorem markedGaussManinLift_eq_of_fiber_transition
    (mark : Diffeomorph IX IP X (S × Y) n)
    (mark' : Diffeomorph IX (ModelWithCorners.prod IB 𝓘(ℝ,V')) X (S × Y') n)
    (hn : 1 ≤ n) (over : ∀ z, (mark z).1 = f z) (over' : ∀ z, (mark' z).1 = f z)
    (x : X) (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x) (transition : Y → Y')
    (eq : ∀ᶠ z in 𝓝 x, (mark' z).2 = transition (mark z).2) :
    markedGaussManinLift mark hn over x hf = markedGaussManinLift mark' hn over' x hf := by
  have atX : (mark' x).2 = transition (mark x).2 := eq.self_of_nhds
  have cx := markedBaseSection_through mark over x
  have c := (markedBaseSection_mdifferentiableAt mark hn x (f x)).continuousAt
  have near := c.tendsto
  rw [cx] at near
  have same : markedBaseSection mark x =ᶠ[𝓝 (f x)] markedBaseSection mark' x := by
    filter_upwards [near.eventually eq] with s hs
    apply mark'.injective
    refine Prod.ext ?_ ?_
    · change (mark' (markedBaseSection mark x s)).1 = (mark' (mark'.symm (s,(mark' x).2))).1
      rw [mark'.apply_symm_apply,over']
      exact congrFun (markedBaseSection_projects mark over x) s
    · change (mark' (markedBaseSection mark x s)).2 = (mark' (mark'.symm (s,(mark' x).2))).2
      rw [mark'.apply_symm_apply,atX,hs]
      change transition (mark (mark.symm (s,(mark x).2))).2 = _
      rw [mark.apply_symm_apply]
  apply Subtype.ext
  apply LinearMap.ext
  intro b
  exact DFunLike.congr_fun (same.mfderiv_eq (I := IB) (I' := IX)) b

end NonlinearHodge.PaperGeometry.SemisimpleEnergy