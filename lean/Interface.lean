import Fixed
namespace Delay.Sample

-- The hypotheses of `certificate` can hold together. The signal is
-- x(t) = t/10 on slabs of length one. It first reaches 1/2 at t = 5.
def D : Int := S/10
-- A line has its midpoint as middle control. The scaled values are integers.
def line (k : Nat) (_ : Nat) (a b : Int) : Int :=
  Curve.eval ⟨D*k,D*k+D/2,D*k+D⟩ a b
def signal : Trace := ⟨line,line,5,5⟩

-- The exact slope is D on every slab. Compare it with both faces.
def margins : Margins := fun _ b =>
  if b.size = 1 then
    some [gap b[0]!.hi 2 (D,D), gap b[0]!.lo (-2) (-D,-D)]
  else none

def early : Window := ⟨0,half,4,6⟩
def band (k : Nat) : Slab :=
  let f := fun (e : Int) => (⟨D*k+e*(2*k),D*k+D/2+e*(2*k+1),D*k+D+e*(2*k+2)⟩ : Curve)
  #[⟨f (-1),f 1⟩]
theorem accepted : accepts margins early #[(0,0)] ((List.range 6).map band) = true := by
  decide +kernel
#print axioms accepted

theorem eval_mono {f g : Curve} {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h0 : f.a ≤ g.a) (h1 : f.b ≤ g.b) (h2 : f.c ≤ g.c) : f.eval a b ≤ g.eval a b := by
  unfold Curve.eval
  exact Int.add_le_add (Int.add_le_add
    (Int.mul_le_mul_of_nonneg_left h0 (Int.mul_nonneg ha ha))
    (Int.mul_le_mul_of_nonneg_left h1 (Int.mul_nonneg (Int.mul_nonneg (by decide) ha) hb)))
    (Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg hb hb))

theorem knot (k i : Nat) : line k i 1 0 = D*k ∧ line k i 0 1 = D*k+D := by
  constructor <;> simp [line,Curve.eval]

theorem ode : ∀ k b, Escape margins signal k b := by
  intro k b es start _ hm fail
  unfold margins at hm
  split at hm
  case isFalse => contradiction
  rename_i size
  injection hm with hm
  subst es
  have h0 : 0 < b.size := by omega
  have s := start 0 (by simpa [starts] using h0)
  simp only [starts,Array.getElem_map,signal,(knot k 0).1] at s
  have get : b[0]! = b[0] := getElem!_pos b 0 h0
  have even : D = 2*(D/2) := by decide
  apply Classical.byContradiction
  intro none
  have pos : ∀ e ∈ [gap b[0]!.hi 2 (D,D), gap b[0]!.lo (-2) (-D,-D)], 0 < e.1 ∧ 0 < e.2 := by
    intro e he
    constructor
    · apply Int.lt_of_not_ge; intro h
      exact none ⟨e,he,1,0,by decide,by decide,by decide,by omega⟩
    · apply Int.lt_of_not_ge; intro h
      exact none ⟨e,he,0,1,by decide,by decide,by decide,by omega⟩
  have hi := pos _ (List.mem_cons_self ..)
  have lo := pos _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  rw [get] at hi lo
  simp only [gap] at hi lo
  apply fail
  intro i hi' a c ha hc _
  have zero : i = 0 := by omega
  subst i
  simp only [signal,line]
  exact ⟨eval_mono ha hc (by dsimp; omega) (by dsimp; omega) (by dsimp; omega),
    eval_mono ha hc (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)⟩

theorem joined : Joined signal := by
  intro k i
  simp only [signal,(knot _ _).1,(knot _ _).2]
  simp [Int.mul_add]

theorem passage : Passage signal 0 half := by
  have d : D = 100000000000 := by decide
  have h : half = 500000000000 := by decide
  refine ⟨by decide,?_,?_⟩
  · intro k hk hq
    have v := hq 0 1 (by decide) (by decide) (by decide)
    simp only [signal,(knot k 0).2,d,h] at v hk ⊢
    omega
  · intro k hq
    simp only [signal,(knot k 0).2,d,h] at hq ⊢
    omega

theorem start : AtKnot signal 0 #[(0,0)] := by
  intro i hi
  have : i = 0 := by simpa using hi
  subst i
  show (0:Int) ≤ line 0 0 1 0 ∧ line 0 0 1 0 ≤ 0
  decide

-- Every hypothesis of `certificate` is met and the bound is not empty.
theorem together : ODEstep ((List.range 6).map band) margins signal ∧ Joined signal ∧ Passage signal 0 half ∧
    AtKnot signal 0 #[(0,0)] ∧ 4 ≤ signal.hitLo ∧ signal.hitHi ≤ 6 :=
  ⟨weaker ode,joined,passage,start,certificate (w := early) (weaker ode) joined passage start accepted⟩
#print axioms together
end Delay.Sample
