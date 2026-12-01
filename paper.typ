#import "@preview/physica:0.9.8": *
#import "@preview/fletcher:0.6.0" as fl
#import "@preview/curryst:0.6.0" as cr
#import "@preview/clean-acmart:0.0.1": acmart, acmart-ccs, acmart-keywords, acmart-ref, to-string

// Custom Macros

#let hidden = (x) => []

#let iso = math.tilde.equiv
#let hom =  fl.edge.with(in-math: true)
#let isWeakerThan = (
  eq: math.subset.eq.sq,
)
#let isWeakerThan = math.subset.sq
  // eq: (
  //   not: $subset.eq.not.sq$
  // )

#let gesr = $"GES"_rho$
#let play = math.triangle.l

#show math.equation.where(block: true) : set block(above: 0.75em)
#show figure: set block(above: 1em, below: 0.5em)


// Setup for template

#let title = [
  Plug and Play: Modular Semantics for Hybrid Quantum Programming Languages
]
#let authors = (
  (
    name: [Jacob Trevor],
    email: [j.trevor.1@research.gla.ac.uk],
    department: [School of Computer Science],
    institute: [University of Glasgow],
    city: [Glasgow],
  ),
)

#let conference = (
  name:  [Super Cool Conference],
  short: [SCC '28],
  year:  [2026],
  date:  [December 2026],
  venue: [Glasgow, UK],
)

#let ccs = (
  (
    generic: [Software and its engineering],
    specific: ([Virtual machines], [Virtual memory], ),
  ),
  (
    generic: [Computer systems organization],
    specific: ([Heterogeneous (hybrid) systems], ),
  ),
)

#show: acmart.with(
  title: title,
  authors: authors,
  conference: conference,
  doi: "https://doi.org/10.1145/0000000000",
  copyright: "cc",
  keywords: ("Virtual machine", "Virtual memory", "Operating system"),
  // Set review to submission ID for the review process or to "none" for the final version.
  // review: [\#001],
)

= Abstract 

#hidden[
Hybrid Quantum Programming Languages (HQPL) are ...
// 
We provide a way to _add languages together_, and, when certain preconditions are met, to automatically derive the semantics of the result from the semantics of the component parts.
// 
TODO: We show some simple subsumption results.
]


= Introduction

Consider the following two tiny programs:
// 
#grid(columns:(1fr, 1fr), [
Program A: 
```
H 0; H 0
```
],[
Program B:
```
H 0; H 0; Meas 0
```
])


Program A is written in a quantum dialect called _Unitary,_
which allows us to sequence gate applications.
// 
It applies the Hadamard gate to qubit 0 twice.
// 
Program B is written in a quantum dialect called _Circuit,_ which allows gate applications as well as effectful (i.e. non-recorded) measurement.
// 
It also applies the Hadamard gate to qubit 0 twice, and then measures qubit 0.
// 
Every _Unitary_ program is also a valid _Circuit_ program --- _Circuit_ syntactically subsumes _Unitary._
// 
Conveniently, the semantics also match up, in the sense that the behaviour of a program in _Unitary_ is equivalent (in some sense) to its behaviour when interpreted as a program in _Circuit._
// 
To be specific, we can give the semantics of _Unitary_ concretely, in terms of a matrix:

$
  "UApp"_n (U) &:= U ; U | G arrow(x)\
  "UApp"_n [|-|] &: CC^(2^n)\
  "UApp"_n [| a; b |] &:= [|b|] dot [|a|]\
  "UApp"_n [|G arrow(x)|] &:= pi(arrow(x))^(-1) compose arrow.t G compose pi(arrow(x))\
$

That is to say, for any gate application, we can concretely compute a matrix which represents its action on some quantum state. 
// 
A program $P$ can be seen as a function $ket(psi) |-> [|P|] ket(psi)$.
// 
With a little manual calculation, we can see that the semantics of Program A is:
$
[| "Prog. A" |]_1 = H dot H = mat(delim:"[", 1,0;0,1)
$


However, when we introduce measurement, things become slightly more complex.
// 
We require a richer representation to handle the multiple possible outcomes of measurement.
// 
We can define a semantics as a completely positive trace-preserving (CPTP) map on density operators:
$
  "Circ"_n (C) &:= &&C; C | G arrow(x) | M x\ \
  "Circ"_n [|-|] &: &&CC^(2^n times 2 ^n) -> CC^(2^n times 2 ^n)\
  "Circ"_n [| a; b |] &:= &&[|b|] compose [|a|]\
  "Circ"_n [|G arrow(x)|] &:= &&
  "let" G' :=  pi_N^(-1) arrow(q) dot arrow.t^N G dot pi_N arrow(q)'\ 
  & "in" &&lambda rho. G rho G^dagger\
  "Circ"_n [| M x|] &:= &&lambda rho . sum_(i in "t", "f") P_i rho P_i^dagger 
$

We can use this to write down functions that represent the semantics of both Program A and Program B:
$
  [| "Prog. A" |] &= lambda rho . (H(H rho H^dagger)H^dagger) 
  = lambda rho. rho \ 

  [| "Prog. B" |] &= lambda rho . sum_(i in "t", "f") P_i (H(H rho H^dagger)H^dagger) P_i^dagger \
  &= lambda rho. sum_(i in "t", "f") P_i rho P_i^dagger
$

Note that where, in the matrix semantics, program A denoted the identity matrix, in the CPTP map semantics it denotes the identity _function_. 
// 
In general, if a program in _Unitary_ denotes a matrix, then its interpretation in _Circuit_ is to apply that matrix to the density operator as if it were a gate.
// 
This is the sense in which the semantics correspond..


The CPTP map semantics of _Circuit_ are more expressive than the matrix semantics of _Unitary_.
// 
However, this expressiveness comes at a cost.
//
To compare programs in _Unitary,_ we simply compare their denotations directly.
// 
Considering only the comparison of the denotations, this requires $2^n times 2 ^n$ comparison operations, where $n$ is the number of qubits in the circuit.


We can do the same for the semantics of circuit, though we must use the Choi matrix representation of CPTP maps.
// 
Ignoring for now the details of constructing the Choi matrix, this results in a matrix of size $2^(2n) times 2^(2n)$.
// 
This represents a quadratic slowdown, compared to checking in _Unitary._
// 
However, the semantics of the two languages are compatible in such a way that if we know that a given pair of programs are equivalent in _Unitary,_ then we know that the corresponding pair of _Circuit_ programs must also be equivalent.

The purpose of this work is to formalise the intuitions we have just alluded to --- that _Unitary_ is somehow _embedded_ into _Circuit_ in a sensible way --- and then exploit this fact to derive faster judgements of program equality.
// 
This is the most obvious material benefit, but there are others.
// 
The way in which we formalise this correspondence leads to a natural notion of _deriving_ semantics --- meaning that we do not need to re-define the semantics of unitary applications for each language we wish to include them in.
// 
Whilst these advantages are clear for this concrete example in quantum programming dialects, the technique I present can be generalised to more complex languages and other semantic domains.


== Contributions:

The contributions of this paper are as follows:

1. A framework for constructing modular syntax, based on _Data Types a la Carte_ @dtalc and _containers_ @Abbott_Altenkirch_Ghani_2005

2. For languages produced by this framework, we show:
  1. Each has a normal form 
  2. How to calculate its semantics from the semantics of its input features
  3. Agreement of semantics when multiple derivations are possible

3. An application of this theory to the domain of quantum programming languages. In so doing:
  1. We provide a formalisation of the underlying quantum information theory in lean 
  2. We show a practical application of our framework to use in verified optimisation or program rewriting.

All of our major results are mechanised in Lean 4 lean theorem prover.
(Provide github link or Zenodo link here.)

= Background & Notation

Let us work in a category $cal(C)$ which is locally cartesian closed and has $W$-types.
// 
Let $cal(C)$ also have all finite coproducts, denoted with $plus.o$. 
// 
We will use $[-,-]$ to denote the copairing morphism --- that is, the universal morphism which makes the coproduct diagram commute:
// 
#figure[
  #fl.diagram($
      A hom("r", "->", label:"inl") hom("dr", "->", f, label-side: #left)
    & A plus.o B hom("d", "-->", [f, g], label-side: #center)
    & B hom("l", "->", label:"inr") hom("dl", "->", g, label-side: #right)\ 
    & C
  $)
]

Categories satisfying these conditions are essentially categories for which martin-lof type theory with W-types (but not M-types) can be used as the internal language.
// 
One such suitable category would be $omega$-*Set*, as laid out by #cite(<Abbott_Altenkirch_Ghani_2005>, form: "prose").

= Modular Syntax with Containers

In order to discuss a modular semantics, we must first have a modular syntax. 
// 
The essential problem of defining syntax in a modular manner was put clearly by Wadler:
// 
#quote[
  The goal is to define a datatype by cases, where one can add new cases to the datatype and new functions over the datatype, without recompiling existing code, and while retaining static type safety (e.g., no casts).
]
// 
This is known as _the expression problem,_ as expressions are a classic case where such a modular datatype is useful.


Swierstra offered a solution to the expression problem in his paper _Data Types a la Carte_ (DTalC) @dtalc.
// 
The idea is to define sets of constructors as _endofunctors_ over the type of subterms.
// 
To take a combination, we define a coproduct over these functors, yielding a new functor.
// 
Given a functor, the actual composite datatype is taken to be the functors fixpoint.
//
Intuitively, this corresponds to expressions having further expressions as subterms, which in turn have expressions as subterms, and so on.


For us, setting up a collection of functors corresponds to splitting a language up into a set of _syntactic features,_ which can be combined to produce a composite languages.
// 
However, there are some issues with Swierstra's presentation.
// 
The biggest obstacle is that the `Fix` function, defined `Fix f = f (Fix f)`, is not terminating.
// 
Lean disallows non-total definitions like this, as they produce an inconsistent system.


Thus, we require an alternative way to handle the problem.
// 
Containers @Abbott_Altenkirch_Ghani_2005 provide a natural way to approach this. 
// 
One can think of a container as a _template,_ specifying some _type of constant data_ and for each, a _type of holes_ which must be filled.
// 
Let us consider for example _sequencing_ as a container.
// 
The constant data need only track that the expression is a sequencing.
// 
One could think of this as a type (`Seq'`) with a single nullary constructor (`mk`).
// 
There are two holes --- the program to execute first, and the program to execute second.
// 
We can represent this diagrammatically, using "\_" for holes:
// 
$ \_ ; \_ $


Categorically, we represent containers as a pair:
// 
$ "Container" := ("Sh" : cal(C), p : cal(C)_(\/"Sh")) $
// 
As the name implies, $"Sh"$ represents the type of shapes for the container.
// 
To understand $p$, we should talk about it's source object.
// 
This represents all possible positions across all possible shapes. 
// 
$p$ is the morphism which associates a specific position to its corresponding shape.
// 
One way to understand this is let $"src"(p) = Sigma_(s :"Sh"), P s$; that is, as the type of (dependent) pairs of shapes and positions.
// 
In this case, $p$ can then be seen as the $"fst"$ function, pulling out the first element of the pair.
// 
Given some element $s : "Sh"$ in a context $U$, the type of positions for that shape $P s$ is the pullback along $s$ and $p$:

#figure()[#fl.diagram($
    Sigma_(s : S) P s
      hom("r", "<-", label: #[$chevron.l s, \_ chevron.r$]) 
      hom("d", "->", label: p) 
  & P s    
      hom("d", "->", label: !) 
  \ "Sh"
      hom("r", "<-", label: s) 
  & top
$)]


== Constructions on Containers

There are two key constructions on containers that we need:
// 
Firstly, it's possible to take the coproduct of two containers, yielding a new container. 
// 
Secondly, it is possible to take the (constructive) fixpoint of a container, and thus generate the relevant AST type.


Containers have a notion of coproduct, which we shall write $":+:"$.
// 
The coproduct of two containers is itself a container, the shape of which is the regular coproduct of the two input shapes.
// 
To define the position function, we use the copairing construction; when we have a left shape, we use the left position function. 

$
  (S_1 play P_1) ":+:" (S_2 play P_2) = (S_1 plus.o S_2) play [P_1, P_2]
$

This gives us a way to compose features together.
// 
However, I have not yet shown how containers can be seen to 'contain' anything.
// 
Intuitively, we want to define a way to _fill the holes_ of the container, much like you you can replace the blanks of the template with real data.
// 
For this, we turn to the _extension_ of a container.
// 
Every container defines a functor, which we call its extension.
// 
To take the extension of a container _into_ some type $X$, we must provide a _shape_ of the container, and then, for each position in that shape, we must provide a value drawn from $X$.
// 
Intuitively, given a container $C$ and a type $X$, we form a new type $[|C|]X$.
// 
As extension is a functor, there must also therefore be a way to lift functions $f : A -> B$ to $[|C|] f : [|C|] A -> [|C|] B$.

$
  [|S play P|] X = Sigma" "s:S, (P s -> X) 
$

The trick we have played is identical to the one Swierstra uses; 
our features are now functors over the type of subterms.
// 
The obvious question to ask is now how to take the _fixed point_ of this functor,
to generate the AST type. 
// 
For a container $C$, this is written $mu C$:
// 
$
  mu (S play P) = mu X. Sigma" "s:S, (P s -> X) 
$
// 
We require that this fixpoint is well defined in our category; equivalently, the ambient category must have $W$-types.
// 
The characteristic property of the fixpoint is that applying the functor to it does 'essentially nothing'; i.e. for all containers $C$, there exists the following isomorphism:

$
  mu C iso C (mu C)
$


== Features for a Quantum Programming Language

Our task now is to find a suitable set of syntactic features for quantum programming.
// 
We require three:
// 
1. Sequencing
2. Unitary application 
3. Measurement
//
The sequencing container we have already seen.
// 
Unitary application and measurement are both examples of _terminal features._
// 
There are no subterms.
// 
All the information resides in the constant data instead.


We will work in a fixed bit-width setting. 
// 
Practically, this means that the type of programs is a family over $NN$ i.e. $"programs" : NN -> "Type"$.
// 
You can think of a $"program" n$ as being a circuit of width $n$.


To measure a qubit, we must know which qubit to target.
// 
On a circuit of width $n$, this is a value of type $"Fin" n$.
// 
Thus, the constant data for measurement is simply $"Fin" n$


The situation for unitary application is similar, but more complicated.
// 
First, of course, we must know which gate to apply. 
// 
Gates are represented by square unitary matrices, with a size $2^w times 2^w$.
// 
We use the standard mathlib representation for matrices, which is as functions from $"Fin" 2^w -> "Fin" 2^w -> X$.
// 
It is convenient to work generically over the type of matrix entries $X$.
// 
To make the relevant mathematics work, $X$ must be a commutative star ring.
// 
The complex numbers satisfy this requirement, as do the integers (with $-^*$ defined as identity).
// 
The complex numbers are the most general and natural choice for $X$, but as represented in lean (by cauchy sequences) there is no constructive decision procedure for deciding their equality.
// 
The simplest way to handle this is thus to simply avoid making the choice, and to allow any commutative star ring be used.
// 
This allows us to use the integers when it is suitable.
// 
A better choice might be the algebraic numbers adjoin $i$ --- numbers which can expressed as the root of a polynomial.

Once a gate (of width $w$) has been selected, we require an ordered list of $w$ targets, each of which must be a distinct member of $"Fin" n$. 
// 
The simplest way to set this up in lean is as an injective function $"Fin" w -> "Fin" n$.
// 
We refer to this as a partial permutation --- one can view it as the first $w$ digits in an $n$-permutation.
// 
In the semantics, it is _completed_ to form a full permutation, and then used to shuffle the qubits for the gates as required.
// 
In practise, it is useful to wrap these details up into their own inductive type, and then use this as the shape of the feature container.

= Modular Semantics

Now that we have defined our syntax, we turn to giving the language a semantics.
// 
A key insight is that this we can reformulate this question as giving a model for an $F$-algebra.


There is a close connection between containers and universal algebra.
// 
A container can essentially be seen as defining the signature of a single-kinded algebra.
// 
The shapes of the container are the operators of the signature, and the position function gives the arities.
// 
Extension is a functor, which we can use to form an $F$-algebra.
// 
The idea is that we can see "extensions into $X$" as "expressions over $X$":
// 
The functor lets us form syntax over some set of base values.
// 
The syntax is shallow --- only one layer deep.


A (model for an) $F$-algebra over an endofunctor $F : cal(C) -> cal(C)$ is comprised of two things. 
// 
Firstly, $A : cal(C)$ an object of $cal(C)$, called the _carrier._
// 
Secondly, a morphism $alpha : F A -> A$ called the action, which takes expressions over $A$ ($F A$) to their values in $A$.
// 
The idea is that $alpha$ defines how to _evaluate_ expressions when we know how to evaluate the sub-parts.
// 
When it exists, the least fixed point of the functor ($mu F$) always has an $F$-algebra structure.
//
This is easy to see; by definition there is an isomorphism $F (mu F) iso mu F$.
// 
We can take the left-to-right direction of this isomorphism to get an action for the algebra:


$ "in" : F (mu F) -> mu F $ 

This is called the _initial algebra_ of $F$.
// 
It is initial because for any other model ($alpha : F A -> A$), there is a unique homomorphism ($"fold" alpha$) between the initial algebra and the model.

#figure(caption: [Universal property of the initial algebra of a functor])[
  #fl.diagram($
    F (mu F) 
      hom("d", ->, label: F ("fold" alpha)) 
      hom("r", ->, label: "in") 
    & mu F hom("d", ->, label:"fold" alpha, label-side: #right)\ 
    F A hom("r", ->, label: alpha)
    & A
  $)
]

The function $"fold" alpha : mu F -> A$ is exactly what we need to define a denotational semantics in $A$ for the AST. 
// 
Equivalently, we can view $"fold"$ as a higher order function:
$
  "fold" : (F A -> A) -> mu F -> A 
$

Intuitively, fold first evaluates the children --- applying fold recursively to each child in `ch`.
// 
This produces an extension into $A$, which can in turn be evaluated directly using $alpha$.
== Coproduct Models 

Now, we turn to compositionality of semantics. 
// 
We would like to be able to give semantics to our features individually, and derive the semantics of coproducts.
//
A coproduct model allows us to do just this.
// 
Given two containers $F, G$, each having a model in $A$, $alpha : F A -> A$, $beta : G A -> A$, we can take their coproduct to yield a model for the coproduct of the containers:
// 
$
  iota[alpha, beta] : (F ":+:" G) A -> A 
$
// 
We refer to $iota[alpha, beta]$ as the coproduct model of $alpha$ and $beta$.
// 
The coproduct model is easy to define.
// 
First, note the following natural isomorphism between the functors $F ":+:" G$ and $X -> F X plus.o G X$:
$
  iota_A : (F ":+:" G) A iso F A plus.o G A
$
// 
The coproduct model can then be seen simply as the relevant component of $iota$ composed with the copairing of $alpha$ and $beta$:
// 
$
  iota[alpha, beta] = [alpha, beta] compose iota
$

= Subsumption

With a methods for defining the syntax and semantics of languages fixed, we can turn to showing that some of our intuitions hold.

One language subsumes another if it is at least as expressive.
// 
i.e. B subsumes A if everything in A can be written in B.
// 
To formalise this idea, we introduce "Semantics preserving functions".
// 
Let $L, M$ be two languages with semantics in the same domain $cal(X)$.
// 
Let the semantic functions be $alpha[|-|] : L -> cal(X)$ and $beta[|-|] : M -> cal(X)$.
// 
A function $f : L -> M$ is semantics preserving if for all programs, the semantics remains the same:
$
  forall p : L, alpha[|p|] = beta [|f (p)|]
$

Equivalently, we may represent this as a diagram:

#figure()[
  #fl.diagram($\
  L hom("rr", f, "->") hom("dr", alpha, "->") && M hom("dl", beta, "->") \
  & cal(X)
  $)
]

$L$ is subsumed by $M$ (written $L prec.eq M$) if there exists such a function from $L -> M$.
// 
Furthermore, we use this notation to denote the type of semantics preserving functions --- i.e. $f : L prec.eq M$.
// 
When there are semantic preserving functions in both directions, the languages are isomorphic with respect to their semantics in the relevant domain.
// 
If there exists only a function in one direction, then the subsumption is _strict._ 
// 
For this, we write $L prec M$.
// 
The intuition for this is that there are program that can be written in $M$ that cannot be expressed in $L$.


The identity function always forms a SPF from a language to itself.
// 
SPFs can be composed to form new semantic preserving functions, using the regular composition of functions.
// 
From this, we obtain also that this composition is associative.
// 
Thus, languages and semantic preserving functions form a category.
// 
This is exactly the slice category over the domain $cal(C)_(\/cal(X))$.
// 
We should note that an isomorphism of languages with respect to their semantics in $cal(X)$ does not imply an isomorphism in $cal(C)_(\/cal(X))$.
// 
Isomorphisms in $cal(C)_(\/cal(X))$ represent essentially syntactic isomorphisms --- i.e. translations from one language to another and back such that exactly the same term is recovered.
// 
This is apparent when one considers that isomorphisms in a slice category imply an isomorphism in the base category.
// 
To obtain a category where semantic isomorphisms are true isomorphisms, we would need to quotient the objects, such that the only endomorphism for any object is the identity morphism.
// 
The elements of objects representing languages in this setting would be equivalence classes of programs.


== Embedding & Canonical forms for Modular Syntax

This is enough to now show several interesting facts, regarding the coproducts of features.
// 
Let $A,B$ be containers, with semantics in the same domain (say $alpha : A X -> X$ and $beta : B X -> X$).
// 
Whenever we take a coproduct, let us assume that the semantics of the result is given by the standard model coproduct defined in section 3.
// 
Given this data, the following subsumption functions are defined:

#figure[$
    (1) && "fold" "inl" &: mu A prec.eq mu (A plus.o B)\
    (2) && "fold" [id, id] &:mu (A plus.o A) prec.eq mu A \
    (3) &&  "fold" ["inr", "inl"] &: mu (A plus.o B) prec.eq mu (B plus.o A)
$]



(1) shows that semantic subsumption also captures syntactic subsumption, so long as the languages have semantics in the same terms.
// 
By specialising to (1) with $B=A$, and then taking (2), we get $A plus.o A tilde.equiv A$.
// 
(3) gives $A plus.o B tilde.equiv B plus.o A$.
// 
This gives a normal form for feature sets; distinct features only, lexicographic ordering.

= Semantic Strength

In order to discuss semantic subsumption, we required that all the features had semantics in the same terms.
// 
However, the initial motivation of this paper was to exploit the benefits of working in different semantic domains.
// 
Thus, we need some way to deal with semantics in different domains in a coherent way.
// 
To do this, consider again the two semantics we presented earlier in section 1.
// 
Given a semantics in gates, we can produce a CPTP map:
// 
$ 
  "CPTP"[|p|] = lambda rho . G[|p|] rho G[|p|]^dagger
$
// 
We can formulate this as a function,
// 
$
  e &: "Gate" n -> "CPTP" n \ 
  e &=  lambda G. lambda rho. G rho G^dagger
$
// 
and rewrite our CPTP semantics as:
// 
$
  "CPTP"[|-|] = e compose G[|-|]
$


The CPTP semantics are in some sense derivable from the gate semantics;
thus we say that gate semantics are _weaker_ than the CPTP semantics.

Not just any function will do for this $e$. 
// 
We would like for there to be _no loss of information_ when converting from a weaker domain to a stronger one. 
// 
This is motivated by intuition; we should not loose information when we add the capability to model measurement.
// 
For this reason, we require that $e$ should be an _embedding._
// 
This means that $e$ has a one-sided inverse, which we call $p$ (for 'projection'). 


Given a pair of semantic domains $cal(X), cal(Y)$, a pair $(e,p)$ are a suitable witness to the fact that $cal(X)$ is weaker than $cal(Y)$ (written $(e,p) : cal(X) isWeakerThan.eq cal(Y)$) when:
$
  e : cal(X) -> cal(Y) \
  p : cal(Y) -> cal(X) \
  p compose e = id_cal(X)
$



Gates and choi matrices are not in fact a suitable pair. 
// 
This is because although gates cleanly embed into choi matrices, the embedding function is not injective.
// 
Gates which differ only by a global phase are mapped to the same choi matrix. 
// 
This is not a problem, as it captures an important physical fact; that measurement is invariant under global phase.
// 
However, it does mean that we in fact need to work with gates quotient global phase.



== Model Compatibility 

Given that one domain is weaker than another ($(e,p) : cal(X) isWeakerThan.eq cal(Y)$), what does it mean for two models ($alpha : F cal(X) -> cal(X)$, $beta : F cal(Y) -> cal(Y)$) to respect this relation?
// 
We would like to be able to write $"fold" beta = e compose "fold" alpha$,
as this is what allows us to lift equality judgements from $cal(X)$ to $cal(Y)$.

This is possible when $e$ forms an algebra homomorphism between $alpha$ and $beta$.
// 
That is to say, the following diagram commutes:
// 
#figure()[
  #fl.diagram($
      F cal(X) hom("d", "->", alpha) 
        hom("r", "->", label: F e) 
    & F cal(Y) hom("d", "->", beta)\
      cal(X) 
        hom("r", "->", label: e)
    & cal(Y)
  $)
]

This is sufficient to show that $e$ forms the desired relation between the two folds.
//
This follows from the initiality of $(mu F, "in")$.
//
To see this, we consider the larger diagram in @hom_etc.
// 
First, note that the outer square and leftmost cell commute by the definition of the initial algebra --- 
$"fold" alpha$ and $"fold" beta$ form algebra homomorphisms between the initial algebra and $alpha$ and $beta$ respectively.
// 
We take as given that the rightmost cell commutes --- that is, that $e$ is an algebra homomorphism between $alpha$ and $beta$.
// 
This gives us a second algebra homomorphism from $"in"$ algebra to $beta$, formed by composition: $e compose "fold" alpha$.
// 
But since $"in"$ is initial, this homomorphism must be equal to the canonical $"fold" beta$.
// 
Thus we have that $"fold" beta = e compose "fold" alpha$.

#figure(caption: [Diagram that is hard to caption])[
  #fl.diagram($
    F (mu F)
        hom("rr", "->", F ("fold" beta))
        hom("dr", "->", label: F ("fold" alpha))
        hom("ddd", "->", label: "in")
      && F cal(Y) 
        hom("dl", "<-", label: F e, label-side: #right)
        hom("ddd", "->", beta)
      \
    & F cal(X)
      hom("d", "->", alpha)
      \
    & cal(X) \
    mu F 
      hom("ur", "-->", "fold" alpha)
      hom("rr", "-->", "fold" beta)
    && cal(Y)
      hom("ul", "<-", e)
  $)
]<hom_etc>



== Deriving Semantics 

Given a pair of semantic domains $cal(X), cal(Y)$, where one is weaker than the other $(e, p) : cal(X) isWeakerThan.eq cal(Y)$ and a model in one of these, we might like to be able to synthesise a compatible model in the other.
// 
In general, this is not possible; in this section, we will discuss why.


=== From Stronger to Weaker 

Given a model in the stronger domain $beta : F cal(Y) -> cal(Y)$, it is possible to derive a model in the weaker domain, simply by composition of functions:
// 
#figure()[
  #fl.diagram($
      F cal(X) hom("d", "-->", alpha) 
        hom("r", "->", label: F e) 
    & F cal(Y) hom("d", "->", beta)\
      cal(X) 
        hom("r", "<-", label: p)
    & cal(Y)
  $)
]

However, this definition is not particularly useful to us in practice.
// 
There are two things to note here.
// 
Firstly, this model is not properly compatible.
// 
While $p$ forms a homomorphism between $cal(Y)$ and $cal(X)$, 
we do not get any guarantee that $e$ forms a homomorphism in the opposite direction.
// 
Thus, this model does not properly support the reasoning we wish to do.

Even when this is the case however, 
// 
This model essentially represents first converting the syntax to the complex domain, evaluating the expression there, and then moving back to the simple one.
// 
In other words, it represents moving to the more complex domain in order to do all the computation.
// 
This runs directly contrary to our initial motivation; the hope was that by working in a simpler domain, we could gain some computational advantage.
// 
Thus, if possible, we would like to have a _native_ model in $cal(X)$ which does not require casting through $cal(Y)$.

=== From Weaker to Stronger

The same construction can be performed in the opposite direction, to generate a stronger model from a weaker one.
// 
This corresponds to projecting from $cal(Y)$ into $cal(X)$. 
// 
This does produce a model for which $e$ is a homomorphism.
// 
However, we have no guarantees about information retention under projection.
// 
Essentially, if $cal(Y)$ contains any additional structure when compared to $cal(X)$, then it is all erased by this projection.

#figure[
  #fl.diagram($
      F cal(X) hom("d", "->", alpha) 
        hom("r", "<-", label: F p)
    & F cal(Y) hom("d", "-->", beta)\
      cal(X) 
        hom("r", "->", label: e) 
    & cal(Y)
  $)
]

There are two cases where this construction does yield a sensible model.
// 
Firstly, when $(e,p)$ form a pair of _true_ inverses; that is when $e compose p = id_cal(Y)$. 
// 
In this case however, $e, p$ form an isomorphism between $cal(X)$ and $cal(Y)$.
//
Therefore, $cal(X)$ is not any simpler than $cal(Y)$.
// 
We find it unlikely that this is useful in practise.


The second case where this construction yields a sensible model is when the functor $F$ itself is invariant under $X$
// 
i.e. $F X = A$ for some object $A$.
// 
This corresponds exactly to terminal features.
// 
$A$ corresponds to a set of constant symbols in the signature of an algebra.
// 
A model for such a feature picks out constants for these symbols in the relevant domain.
// 
It is possible to take the value one of these constants in $cal(X)$  and use $e$ to choose the corresponding value in $cal(Y)$.
// 
Thus, for terminal features, it makes sense to discuss a _weakest_ semantics in which they can be defined, and derive the definitions in all stronger models.

== Compatibility of Coproduct Models

Consider a pair of features $F, G : cal(C) -> cal(C)$, and a pair of domains, one weaker than the other $(e, p) : cal(X) isWeakerThan.eq cal(Y)$.
// 
Each feature has a model in each domain i.e. 

#grid(columns: (1fr, 1fr), inset: 3pt,
  $ alpha_F : F cal(X) -> cal(X) $,
  $ alpha_G : G cal(X) -> cal(X) $,
  $ beta_F : F cal(Y) -> cal(Y) $,
  $ beta_G : F cal(Y) -> cal(Y) $,
)

The $alpha$ models are in $cal(X)$, the $beta$ models are in $cal(Y)$. 
// 
In this case, we can form two coproduct models:

$ 
  iota[alpha_F, alpha_G ] : (F ":+:" G)" "cal(X) -> cal(X) \ \
  iota[beta_F, beta_G ] : (F ":+:" G)" "cal(Y) -> cal(Y)
$

Given that the input models are compatible in the suitable way, then the coproduct models are also compatible:

#grid(columns: (1fr, 1fr), inset: 3pt,
  $ beta_F compose F e = e compose alpha_F $,
  $ beta_G compose G e = e compose alpha_G $
)

$
  iota[beta_F, beta_G ] compose (F ":+:" G) e &= e compose iota[alpha_F, alpha_G ] \
  &= e compose [alpha_F, alpha_G ] compose iota \
  & = [e compose alpha_F, e compose alpha_G ] compose iota \
  & = [beta_F compose F e, beta_G compose G e ] compose iota\
  & = [beta_F, beta_G] compose [F e, G e] compose iota \
  & = [beta_F, beta_G] compose iota compose (F ":+:" G) e\
  & = iota[beta_F, beta_G] compose (F ":+:" G) e\
$


#bibliography("refs.bib", style: "association-for-computing-machinery")